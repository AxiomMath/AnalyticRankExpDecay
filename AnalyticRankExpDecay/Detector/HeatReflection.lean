module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Mellin.Converse
import AnalyticRankExpDecay.Detector.HeatSum.MellinInversion
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.Primitive.OrderOne
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# Reflection of the heat sum and the numerator length

For a native primitive twist `Δ ∈ 𝒞_{f,s₀,r₀}` the heat sum
`B_Δ(v) = ∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} (n v / C_Δ)^{κ_f} e^{-n v / C_Δ} / Γ(κ_f)` is the inverse
Mellin transform of the primitive central completion `Λ_Δ` on the line
`Re s = 3/4`. Moving the line to `Re s = -3/4` (the completion decays exponentially in vertical
strips) and applying the functional equation `Λ_Δ(s) = ε_Δ Λ_Δ(-s)` gives the reflection
`B_Δ(1/v) = ε_Δ B_Δ(v)`. The second result bounds the numerator length `Y_v` of the detector by
an explicit power of the discriminant scale.

Conventions for the fixed data of the analytic part:
`f` is a newform; `s₀ ∈ {±1}` and `r₀` with `(r₀, Q_f) = 1` and `s₀ r₀ ≡ 1 (mod 4)` determine the
native coprime class `𝒞_{f,s₀,r₀} = localClass f s₀ r₀`; `0 < a_e < a₀ < a₁ < a_f` with
`I = [a₀, a₁]` containing the support of a smooth nonnegative weight `Φ` and
`I^ext = [a_e, a_f]`. Every constant is chosen before `D`, `j`, `m`, `v`, `u`, `w`, `y`, the
twist and the model state are quantified, and may depend on all the fixed data; "`D` above one
fixed threshold" is `∃ D₀, ∀ D ≥ D₀`, and `L = log D = logScale D`.

## Main results

* `heatSum_inv_eq_rootNumber_mul`: `B_Δ(1/v) = ε_Δ B_Δ(v)` for `Δ ∈ 𝒞_{f,s₀,r₀}` and `v > 0`.
* `two_mul_numeratorLength_le`: `2 Y_v ≤ C D^{1 - v/2} L²` for `D` above a fixed threshold and
  `0 < v ≤ 1/2`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the reflection
  `B_Δ(1/v) = ε_Δ B_Δ(v)` and the numerator length `Y_v`).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter

open scoped Topology

/-- `(1/v)^(-z) = v^z` for positive real `v` and (nonvanishing) complex `z`. -/
private lemma inv_cpow_neg {v : ℝ} (hv : 0 < v) (z : ℂ) :
    ((1 / v : ℝ) : ℂ) ^ (-z) = (v : ℂ) ^ z := by
  have hvne : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hz1 : ((1 / v : ℝ) : ℂ) = (v : ℂ)⁻¹ := by
    rw [Complex.ofReal_div]
    rw [inv_eq_one_div]
    rfl
  have hz1n : ((1 / v : ℝ) : ℂ) ≠ 0 := by
    rw [hz1]
    exact inv_ne_zero hvne
  have hcpow {c w : ℂ} (hc : c ≠ 0) : c ^ w = Complex.exp (Complex.log c * w) := by
    rw [Complex.cpow_def]
    simp [hc]
  have hreal : Real.log ((1 / v : ℝ)) = -Real.log v := by
    simp [Real.log_inv]
  have hlog1 : Complex.log ((1 / v : ℝ) : ℂ) = (-Real.log v : ℂ) := by
    calc
      Complex.log ((1 / v : ℝ) : ℂ) = (Real.log (1 / v : ℝ) : ℂ) := by
        exact (Complex.ofReal_log (by positivity : 0 ≤ (1 / v : ℝ))).symm
      _ = (-Real.log v : ℂ) := by
        rw [hreal, Complex.ofReal_neg]
  have hlog2 : Complex.log (v : ℂ) = (Real.log v : ℂ) :=
    (Complex.ofReal_log (by positivity : 0 ≤ v)).symm
  calc
    ((1 / v : ℝ) : ℂ) ^ (-z) = Complex.exp (Complex.log ((1 / v : ℝ) : ℂ) * (-z)) := hcpow hz1n
    _ = Complex.exp (((-Real.log v : ℝ) : ℂ) * (-z)) := by
      rw [hlog1, Complex.ofReal_neg]
    _ = Complex.exp ((Real.log v : ℂ) * z) := by
      congr 1
      push_cast
      ring
    _ = Complex.exp (Complex.log (v : ℂ) * z) := by rw [hlog2]
    _ = (v : ℂ) ^ z := by
      rw [← hcpow hvne]

/-- For each `θ > 0`, `(1 + t²) e^(-θ|t|)` is bounded in `t`. -/
private lemma exists_one_add_sq_mul_exp_neg_le {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t : ℝ, (1 + t ^ 2) * Real.exp (-(θ * |t|)) ≤ Q := by
  have hdec : Filter.Tendsto (fun w : ℝ => w ^ 2 * Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdec 1 (by norm_num)
  have hB (w : ℝ) (hw : N ≤ w) : w ^ 2 * Real.exp (-w) ≤ 1 := by
    have h' : |w ^ 2 * Real.exp (-w)| < 1 := by
      simpa [Real.dist_eq, sub_zero] using hN w hw
    exact le_of_lt (lt_of_le_of_lt (le_abs_self (w ^ 2 * Real.exp (-w))) h')
  let B' : ℝ := max N 0
  have hB1 : ∀ w : ℝ, B' ≤ w → w ^ 2 * Real.exp (-w) ≤ 1 := by
    intro w hw
    exact hB w (le_trans (le_max_left N 0) hw)
  have hpowB : ∀ w : ℝ, 0 ≤ w → w ^ 2 * Real.exp (-w) ≤ max (B' ^ 2) 1 := by
    intro w hw
    by_cases hwb : w ≤ B'
    · have h1 : w ^ 2 ≤ B' ^ 2 := by
        simpa [pow_two] using (mul_self_le_mul_self hw hwb)
      have h2 : w ^ 2 * Real.exp (-w) ≤ w ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg w) (Real.exp_le_one_iff.mpr (by nlinarith [hw]))
      have h3 : w ^ 2 * Real.exp (-w) ≤ B' ^ 2 := le_trans h2 h1
      exact le_trans h3 (le_max_left (B' ^ 2) 1)
    · have hwb' : B' ≤ w := le_of_not_ge hwb
      exact le_trans (hB1 w hwb') (le_max_right (B' ^ 2) 1)
  let C2 : ℝ := max (B' ^ 2) 1
  have hθc : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(θ * u)) ≤ C2 / θ ^ 2 := by
    intro u hu
    have h1 : (θ * u) ^ 2 * Real.exp (-(θ * u)) ≤ C2 := by
      exact hpowB (θ * u) (mul_nonneg hθ.le hu)
    have hmul : u ^ 2 * Real.exp (-(θ * u)) = (1 / θ ^ 2) *
        ((θ * u) ^ 2 * Real.exp (-(θ * u))) := by
      have hθn : θ ≠ 0 := hθ.ne'
      field_simp [hθn]
    have hle : (1 / θ ^ 2) * ((θ * u) ^ 2 * Real.exp (-(θ * u))) ≤ (1 / θ ^ 2) * C2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc
      u ^ 2 * Real.exp (-(θ * u)) = (1 / θ ^ 2) * ((θ * u) ^ 2 * Real.exp (-(θ * u))) := hmul
      _ ≤ (1 / θ ^ 2) * C2 := hle
      _ = C2 / θ ^ 2 := by ring
  have hC2nn : 0 ≤ C2 := by
    dsimp [C2]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right (B' ^ 2) 1)
  refine ⟨1 + C2 / θ ^ 2, by
    have hq : 0 ≤ C2 / θ ^ 2 := div_nonneg hC2nn (sq_nonneg θ)
    nlinarith, ?_⟩
  intro t
  have hlt : |t| ^ 2 = t ^ 2 := by rw [sq_abs]
  have h1 : t ^ 2 * Real.exp (-(θ * |t|)) ≤ C2 / θ ^ 2 := by
    rw [← hlt]
    exact hθc |t| (abs_nonneg t)
  have h2 : Real.exp (-(θ * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hθ, abs_nonneg t])
  calc
    (1 + t ^ 2) * Real.exp (-(θ * |t|)) = 1 * Real.exp (-(θ * |t|)) + t ^ 2 * Real.exp
        (-(θ * |t|)) := by
      ring
    _ ≤ 1 + C2 / θ ^ 2 := by nlinarith [h1, h2]

/-- **Reflection of the heat sum.** For every native primitive twist `Δ ∈ 𝒞_{f,s₀,r₀}` and `v > 0`,
`B_Δ(1/v) = ε_Δ B_Δ(v)`. -/
theorem heatSum_inv_eq_rootNumber_mul (f : HolomorphicNewform)
    {s₀ r₀ : ℤ} (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) {v : ℝ} (hv : 0 < v) :
    heatSum f Δ (1 / v) = primitiveRootNumber f Δ * heatSum f Δ v := by
  rcases localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ with ⟨hfund, hodd, hcop⟩
  let Λ : ℂ → ℂ := primitiveCentralCompletion f Δ
  let ε : ℂ := primitiveRootNumber f Δ
  have hDiff : Differentiable ℂ Λ := by
    dsimp [Λ]
    exact differentiable_primitiveCentralCompletion f Δ
  -- Mellin inversion at `1/v` and at `v`
  have hm1 : heatSum f Δ (1 / v) = verticalIntegral (3 / 4)
      (fun z : ℂ => primitiveCentralCompletion f Δ z * ((1 / v : ℝ) : ℂ) ^ (-z)) :=
    heatSum_eq_verticalIntegral f hfund hodd hcop (v := 1 / v) (one_div_pos.mpr hv)
  have hm2 : heatSum f Δ v = verticalIntegral (3 / 4)
      (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^ (-z)) :=
    heatSum_eq_verticalIntegral f hfund hodd hcop (v := v) hv
  have hfe (z : ℂ) : primitiveCentralCompletion f Δ z = ε * primitiveCentralCompletion f Δ
      (-z) := by
    dsimp [ε]
    exact primitiveCentralCompletion_eq_primitiveRootNumber_mul f Δ z
  have hpowint (z : ℂ) : primitiveCentralCompletion f Δ z * ((1 / v : ℝ) : ℂ) ^ (-z) =
      ε * (primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^ z) := by
    rw [hfe z, inv_cpow_neg hv z]
    ring
  have hstep1 : verticalIntegral (3 / 4)
      (fun z : ℂ => primitiveCentralCompletion f Δ z * ((1 / v : ℝ) : ℂ) ^ (-z)) =
      ε * verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^
          z) := by
    calc
      verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ z * ((1 / v : ℝ) : ℂ) ^
          (-z))
          = verticalIntegral (3 / 4)
              (fun z : ℂ => ε * (primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^ z)) := by
            congr 1
            funext z
            exact hpowint z
      _ = ε * verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^
          z) := by
        unfold verticalIntegral
        rw [← smul_eq_mul]
        rw [MeasureTheory.integral_const_mul]
        rw [smul_eq_mul]
        ring
  -- change of variables `t ↦ -t` inside the vertical integral
  have hstep2 : verticalIntegral (3 / 4)
        (fun z : ℂ => primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^ z) =
      verticalIntegral (-(3 / 4)) (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^
          (-z)) := by
    unfold verticalIntegral
    congr 1
    dsimp
    conv_lhs =>
      rw [← MeasureTheory.integral_neg_eq_self]
    congr 1
    funext u
    simp only [Complex.ofReal_neg, Complex.ofReal_div]
    congr 2
    · ring
    · ring
  -- the vertical line can be moved from `-3/4` to `3/4` (a contour shift)
  have hKraw : ∃ K : ℝ, ∀ s : ℂ, ‖Λ s‖ ≤ K * Real.exp (K * ‖s‖ ^ (3 / 2 : ℝ)) := by
    rcases (entireOrderAtMostOne_primitiveCentralCompletion f Δ).2 (1 / 2) (by norm_num)
        with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro s
    convert hK s using 1
    congr 1
    norm_num
  rcases hKraw with ⟨K₀, hK₀⟩
  let Kc : ℝ := max 1 (max K₀ 0)
  have hKc0 : 0 ≤ Kc := by
    dsimp [Kc]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hKc1 : 1 ≤ Kc := by
    dsimp [Kc]
    exact le_max_left _ _
  have hK₀le : K₀ ≤ Kc := by
    dsimp [Kc]
    exact le_trans (le_max_left K₀ 0) (le_max_right 1 (max K₀ 0))
  have hKc' : ∀ s : ℂ, ‖Λ s‖ ≤ Kc * Real.exp (Kc * ‖s‖ ^ (3 / 2 : ℝ)) := by
    intro s
    have h1 : K₀ ≤ Kc := hK₀le
    have h2 : K₀ * ‖s‖ ^ (3 / 2 : ℝ) ≤ Kc * ‖s‖ ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg s) _)
    calc
      ‖Λ s‖ ≤ K₀ * Real.exp (K₀ * ‖s‖ ^ (3 / 2 : ℝ)) := hK₀ s
      _ ≤ Kc * Real.exp (Kc * ‖s‖ ^ (3 / 2 : ℝ)) := by
        exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hKc0
  have hsplit (s : ℂ) : Kc * ‖s‖ ^ (3 / 2 : ℝ) ≤ ‖s‖ ^ (2 : ℝ) + Kc ^ 4 := by
    by_cases hsle : ‖s‖ ≤ Kc ^ 2
    · have h1 : ‖s‖ ^ (3 / 2 : ℝ) ≤ (Kc ^ 2) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg s) hsle (by norm_num)
      have h2 : (Kc ^ 2) ^ (3 / 2 : ℝ) = Kc ^ 3 := by
        calc
          (Kc ^ 2) ^ (3 / 2 : ℝ) = (Kc ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
            congr 1
            exact (Real.rpow_natCast Kc 2).symm
          _ = Kc ^ ((2 : ℝ) * (3 / 2 : ℝ)) := (Real.rpow_mul hKc0 (2 : ℝ) (3 / 2 : ℝ)).symm
          _ = Kc ^ (3 : ℝ) := by
            congr 1
            norm_num
          _ = Kc ^ 3 := by
            exact Real.rpow_natCast Kc 3
      have h3 : Kc * ‖s‖ ^ (3 / 2 : ℝ) ≤ Kc * Kc ^ 3 :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) hKc0
      have h5 : Kc * ‖s‖ ^ (3 / 2 : ℝ) ≤ Kc ^ 4 := by
        simpa [show Kc * Kc ^ 3 = Kc ^ 4 by ring] using h3
      have hnn : 0 ≤ ‖s‖ ^ (2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
      calc
        Kc * ‖s‖ ^ (3 / 2 : ℝ) ≤ Kc ^ 4 := h5
        _ ≤ ‖s‖ ^ (2 : ℝ) + Kc ^ 4 := by
          simp
    · have hle : Kc ^ 2 ≤ ‖s‖ := le_of_not_ge hsle
      have hsqrt : Kc ≤ ‖s‖ ^ (1 / 2 : ℝ) := by
        have h1 : (Kc ^ 2) ^ (1 / 2 : ℝ) = Kc := by
          calc
            (Kc ^ 2) ^ (1 / 2 : ℝ) = (Kc ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              congr 1
              exact (Real.rpow_natCast Kc 2).symm
            _ = Kc ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hKc0 (2 : ℝ) (1 / 2 : ℝ)).symm
            _ = Kc ^ (1 : ℝ) := by
              congr 1
              norm_num
            _ = Kc := by rw [Real.rpow_one]
        have h2 : (Kc ^ 2) ^ (1 / 2 : ℝ) ≤ ‖s‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg Kc) hle (by norm_num)
        rw [← h1]
        exact h2
      by_cases hs0 : ‖s‖ = 0
      · have : Kc = 0 := by nlinarith [hle]
        simp [this, hs0]
      · have hpos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hs0)
        have h3 : Kc * ‖s‖ ^ (3 / 2 : ℝ) ≤ ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg (norm_nonneg s) _)
        have h4 : ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ) = ‖s‖ ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos (1 / 2 : ℝ) (3 / 2 : ℝ)]
          congr 1
          ring
        have hKc4 : 0 ≤ Kc ^ 4 := by positivity
        nlinarith [h3.trans_eq h4, hKc4]
  have horder : ∀ s : ℂ, ‖Λ s‖ ≤ (Kc * Real.exp (Kc ^ 4)) * Real.exp (‖s‖ ^ (2 : ℝ)) := by
    intro s
    have hE : Real.exp (Kc * ‖s‖ ^ (3 / 2 : ℝ)) ≤ Real.exp (‖s‖ ^ (2 : ℝ) + Kc ^ 4) :=
      Real.exp_le_exp.mpr (hsplit s)
    calc
      ‖Λ s‖ ≤ Kc * Real.exp (Kc * ‖s‖ ^ (3 / 2 : ℝ)) := hKc' s
      _ ≤ Kc * Real.exp (‖s‖ ^ (2 : ℝ) + Kc ^ 4) := mul_le_mul_of_nonneg_left hE hKc0
      _ = (Kc * Real.exp (Kc ^ 4)) * Real.exp (‖s‖ ^ (2 : ℝ)) := by
        rw [Real.exp_add]
        ring
  -- strip decay on the two vertical lines
  obtain ⟨C, hstrip⟩ := primitiveCentralCompletion_strip_decay f
    (θ := 1 / 2) (by norm_num) (by nlinarith [Real.pi_gt_three])
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := by
    dsimp [C']
    exact le_trans (by norm_num : (0 : ℝ) ≤ 0) (le_max_right C 0)
  rcases exists_one_add_sq_mul_exp_neg_le (θ := 1 / 2) (by norm_num) with ⟨Q, hQ0, hQ⟩
  let M : ℝ := C' * Q
  have haLine : ∀ t : ℝ, ‖Λ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2) := by
    dsimp [Λ]
    intro t
    have h1 := hstrip (-(3 / 4 : ℝ)) t (by norm_num : |-(3 / 4 : ℝ)| ≤ 3 / 4)
    have h1' : ‖Λ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C' * Real.exp
        (-(1 / 2 * |t|)) := by
      have hc_le : C ≤ C' := by
        dsimp [C']
        exact le_max_left C 0
      calc
        ‖primitiveCentralCompletion f Δ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-(1 / 2) * |t|) := h1
        _ ≤ C' * Real.exp (-(1 / 2) * |t|) := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le
        _ = C' * Real.exp (-(1 / 2 * |t|)) := by rw [neg_mul]
    have he : Real.exp (-(1 / 2 * |t|)) ≤ Q / (1 + t ^ 2) := by
      have ht : 0 < 1 + t ^ 2 := by positivity
      rw [div_eq_mul_inv]
      have hle : (1 + t ^ 2) * Real.exp (-(1 / 2 * |t|)) ≤ Q := by
        have hQ' := hQ t
        simpa [mul_comm, mul_left_comm, mul_assoc] using hQ'
      exact (le_div_iff₀ ht).mpr (by
        have hE : Real.exp (-(1 / 2 * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr
            (by nlinarith [abs_nonneg t])
        simpa [mul_comm, mul_left_comm, mul_assoc] using hle)
    calc
      ‖Λ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C' * Real.exp (-(1 / 2 * |t|)) := h1'
      _ ≤ C' * (Q / (1 + t ^ 2)) := mul_le_mul_of_nonneg_left he hC'0
      _ = M / (1 + t ^ 2) := by
        dsimp [M]
        ring
  have hbLine : ∀ t : ℝ, ‖Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2) := by
    dsimp [Λ]
    intro t
    have h1 := hstrip (3 / 4) t (by norm_num : |(3 / 4 : ℝ)| ≤ 3 / 4)
    have h1' : ‖Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C' * Real.exp (-(1 / 2 * |t|)) := by
      have hc_le : C ≤ C' := by
        dsimp [C']
        exact le_max_left C 0
      calc
        ‖Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(1 / 2) * |t|) := h1
        _ ≤ C' * Real.exp (-(1 / 2) * |t|) := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le
        _ = C' * Real.exp (-(1 / 2 * |t|)) := by rw [neg_mul]
    have he : Real.exp (-(1 / 2 * |t|)) ≤ Q / (1 + t ^ 2) := by
      have ht : 0 < 1 + t ^ 2 := by positivity
      rw [div_eq_mul_inv]
      have hle : (1 + t ^ 2) * Real.exp (-(1 / 2 * |t|)) ≤ Q := by
        have hQ' := hQ t
        simpa [mul_comm, mul_left_comm, mul_assoc] using hQ'
      exact (le_div_iff₀ ht).mpr (by
        have hE : Real.exp (-(1 / 2 * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr
            (by nlinarith [abs_nonneg t])
        simpa [mul_comm, mul_left_comm, mul_assoc] using hle)
    calc
      ‖Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C' * Real.exp (-(1 / 2 * |t|)) := h1'
      _ ≤ C' * (Q / (1 + t ^ 2)) := mul_le_mul_of_nonneg_left he hC'0
      _ = M / (1 + t ^ 2) := by
        dsimp [M]
        ring
  have hB2 : 0 < (2 : ℝ) := by norm_num
  have hB1 : 0 < Kc * Real.exp (Kc ^ 4) := by positivity
  have hshift : (∫ t : ℝ,
        (v : ℂ) ^ (-((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) * Λ
            ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ,
        (v : ℂ) ^ (-((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) * Λ
            ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    AnalyticRankExpDecay.Mellin.integral_cpow_mul_eq_of_strip (Λ := Λ) (a := -(3 / 4)) (b := 3 / 4) (M := M)
      (B₁ := Kc * Real.exp (Kc ^ 4)) (B₂ := 2) (y := v)
      (by norm_num) hDiff hB1 hB2 horder haLine hbLine hv
  have hstep3 : verticalIntegral (-(3 / 4)) (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ)
      ^ (-z)) =
      verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^
          (-z)) := by
    unfold verticalIntegral
    congr 1
    calc
      ∫ t : ℝ, Λ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) *
          (v : ℂ) ^ (-((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I))
          = ∫ t : ℝ, (v : ℂ) ^ (-((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) *
              Λ ((↑(-(3 / 4 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) := by
        congr 1
        funext t
        ring
      _ = ∫ t : ℝ, (v : ℂ) ^ (-((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := hshift
      _ = ∫ t : ℝ, Λ ((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              (v : ℂ) ^ (-((↑(3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
        congr 1
        funext t
        ring
  calc
    heatSum f Δ (1 / v) = verticalIntegral (3 / 4)
        (fun z : ℂ => primitiveCentralCompletion f Δ z * ((1 / v : ℝ) : ℂ) ^ (-z)) := hm1
    _ = ε * verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ (-z) * (v : ℂ) ^
        z) := hstep1
    _ = ε * verticalIntegral (-(3 / 4)) (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^
        (-z)) := by
      rw [hstep2]
    _ = ε * verticalIntegral (3 / 4) (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^
        (-z)) := by
      rw [hstep3]
    _ = ε * heatSum f Δ v := by
      rw [hm2]
    _ = primitiveRootNumber f Δ * heatSum f Δ v := by
      dsimp [ε]

/-- **Finite numerator length.** For `D` above one fixed threshold and `0 < v ≤ 1/2`,
`2 Y_v ≤ C D^{1 - v/2} L²` with `C` depending only on `f` and the fixed cutoff parameters. (The
threshold is needed: for small `D` the right side tends to `0` while `Y_v ≥ 1`.) -/
theorem two_mul_numeratorLength_le (f : HolomorphicNewform) {ae a₀ af : ℝ} (hae : 0 < ae)
    (h0 : ae < a₀) (h1 : a₀ < af) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ v : ℝ, 0 < v → v ≤ 1 / 2 →
      2 * (numeratorLength f D a₀ ae af v : ℝ) ≤ C * D ^ (1 - v / 2) * logScale D ^ 2 := by
  have hae_lt_af : ae < af := lt_trans h0 h1
  have ha₀_pos : 0 < a₀ := lt_trans hae h0
  have haf_pos : 0 < af := lt_trans ha₀_pos h1
  have hlevel_pos : (0 : ℝ) < (level f : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) f.one_le_q)
  let Csc : ℝ := Real.sqrt (level f : ℝ) / (2 * Real.pi)
  have hCsc_pos : 0 < Csc := by
    dsimp [Csc]
    exact div_pos (Real.sqrt_pos.mpr hlevel_pos) (by positivity)
  let Cext : ℝ := Csc * af
  have hCext_pos : 0 < Cext := mul_pos hCsc_pos haf_pos
  let k : ℝ := Real.log (Csc * a₀)
  let Ck : ℝ := max 1 (Real.exp (-(k / 4)))
  have hCk_pos : 0 < Ck := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let z0 : ℝ := Real.sqrt 2 * (Real.log 2) ^ 2
  have hz0_pos : 0 < z0 := by
    dsimp [z0]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos (Real.log_pos (by norm_num)))
  let C : ℝ := 2 * (Cext * Ck) + 2 / z0
  refine ⟨2, C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro D hD v hv hvle
    have hDpos : 0 < D := by linarith
    have hDone : 1 ≤ D := by linarith
    let Z : ℝ := D ^ (1 - v / 2) * logScale D ^ 2
    let X : ℝ :=
      extendedScale f D ae af * Real.exp (-(v * lowerLogScale f D a₀ / 2)) * logScale D ^ 2
    have hCsc_a0_pos : 0 < Csc * a₀ := mul_pos hCsc_pos ha₀_pos
    have hsq_level_pos : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.mpr hlevel_pos
    -- (1) the extended scale is at most `Cext * D`
    let S : Set ℝ := ((fun y : ℝ => conductorScale f D y) '' Set.Icc ae af)
    have hS_ne : S.Nonempty := by
      refine ⟨conductorScale f D ae, ?_⟩
      refine Set.mem_image_of_mem _ ?_
      exact ⟨le_rfl, le_of_lt hae_lt_af⟩
    have hS_ub : ∀ b ∈ S, b ≤ Cext * D := by
      intro b hb
      rcases hb with ⟨y, hy, rfl⟩
      have hy2 : y ≤ af := (Set.mem_Icc.mp hy).2
      have h1' : Real.sqrt (level f : ℝ) * D * y ≤ Real.sqrt (level f : ℝ) * D * af := by
        exact mul_le_mul_of_nonneg_left hy2 (mul_nonneg hsq_level_pos.le hDpos.le)
      have hle : conductorScale f D y ≤ Real.sqrt (level f : ℝ) * D * af / (2 * Real.pi) := by
        dsimp [conductorScale]
        exact div_le_div_of_nonneg_right h1' (by positivity)
      calc
        conductorScale f D y ≤ Real.sqrt (level f : ℝ) * D * af / (2 * Real.pi) := hle
        _ = Cext * D := by
          dsimp [Cext, Csc]
          ring
    have hext_le : extendedScale f D ae af ≤ Cext * D := by
      change sSup S ≤ Cext * D
      exact csSup_le hS_ne hS_ub
    have hS_bdd : BddAbove S := ⟨Cext * D, hS_ub⟩
    have hext_nonneg : 0 ≤ extendedScale f D ae af := by
      change 0 ≤ sSup S
      have hmem : conductorScale f D ae ∈ S := by
        refine Set.mem_image_of_mem _ ?_
        exact ⟨le_rfl, le_of_lt hae_lt_af⟩
      have hle0 : (0 : ℝ) ≤ conductorScale f D ae := by
        dsimp [conductorScale]
        positivity
      exact le_trans hle0 (le_csSup hS_bdd hmem)
    -- (2) the log of the conductor scale at `a₀` is `logScale D + k`
    have hclog : Real.log (conductorScale f D a₀) = logScale D + k := by
      calc
        Real.log (conductorScale f D a₀) = Real.log ((Csc * a₀) * D) := by
          dsimp [Csc, conductorScale]
          ring_nf
        _ = Real.log (Csc * a₀) + Real.log D := Real.log_mul hCsc_a0_pos.ne' hDpos.ne'
        _ = Real.log D + Real.log (Csc * a₀) := by rw [add_comm]
        _ = logScale D + k := rfl
    -- (3) split the exponential
    have hexp_decomp :
        Real.exp (-(v * lowerLogScale f D a₀ / 2)) =
          D ^ (-(v / 2 : ℝ)) * Real.exp (-(v * k / 2)) := by
      unfold lowerLogScale logConductor
      rw [hclog]
      calc
        Real.exp (-(v * (logScale D + k) / 2)) =
            Real.exp ((-(v / 2 : ℝ)) * logScale D + (-(v * k / 2))) := by
          congr 1
          ring
        _ = Real.exp ((-(v / 2 : ℝ)) * logScale D) * Real.exp (-(v * k / 2)) := by
          rw [Real.exp_add]
        _ = D ^ (-(v / 2 : ℝ)) * Real.exp (-(v * k / 2)) := by
          congr 1
          rw [logScale, Real.rpow_def_of_pos hDpos]
          congr 1
          ring
    -- (4) the `k`-part of the exponential is bounded by `Ck`
    have hexp_k_le : Real.exp (-(v * k / 2)) ≤ Ck := by
      dsimp [Ck]
      by_cases hk : 0 ≤ k
      · have hle0 : -(v * k / 2) ≤ 0 := by
          nlinarith [mul_nonneg hv.le hk]
        have he : Real.exp (-(v * k / 2)) ≤ 1 := Real.exp_le_one_iff.mpr hle0
        exact le_trans he (le_max_left _ _)
      · have hkneg : k < 0 := lt_of_not_ge hk
        have hprod : (0 : ℝ) ≤ k * (2 * v - 1) :=
          mul_nonneg_of_nonpos_of_nonpos hkneg.le (by nlinarith [hvle])
        have hle : -(v * k / 2) ≤ -(k / 4) := by
          nlinarith [hprod]
        have he : Real.exp (-(v * k / 2)) ≤ Real.exp (-(k / 4)) := Real.exp_le_exp.mpr hle
        exact le_trans he (le_max_right _ _)
    have hexp_le : Real.exp (-(v * lowerLogScale f D a₀ / 2)) ≤ D ^ (-(v / 2 : ℝ)) * Ck := by
      rw [hexp_decomp]
      exact mul_le_mul_of_nonneg_left hexp_k_le (Real.rpow_pos_of_pos hDpos _).le
    -- (5) `X ≤ (Cext * Ck) * Z`
    have hprodD : D * D ^ (-(v / 2 : ℝ)) = D ^ (1 - v / 2 : ℝ) := by
      calc
        D * D ^ (-(v / 2 : ℝ)) = D ^ (1 : ℝ) * D ^ (-(v / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = D ^ (1 + (-(v / 2 : ℝ))) := (Real.rpow_add hDpos _ _).symm
        _ = D ^ (1 - v / 2 : ℝ) := rfl
    have hextProduct : extendedScale f D ae af *
          Real.exp (-(v * lowerLogScale f D a₀ / 2)) ≤
        (Cext * D) * (D ^ (-(v / 2 : ℝ)) * Ck) := by
      exact mul_le_mul (a := extendedScale f D ae af) (b := Cext * D)
        (c := Real.exp (-(v * lowerLogScale f D a₀ / 2)))
        (d := D ^ (-(v / 2 : ℝ)) * Ck)
        hext_le hexp_le (Real.exp_pos _).le (mul_nonneg (le_of_lt hCext_pos) hDpos.le)
    have hX_le : X ≤ (Cext * Ck) * Z := by
      dsimp [X, Z]
      calc
        extendedScale f D ae af * Real.exp (-(v * lowerLogScale f D a₀ / 2)) * logScale D ^ 2 ≤
            (Cext * D) * (D ^ (-(v / 2 : ℝ)) * Ck) * logScale D ^ 2 := by
          exact mul_le_mul
            (a := extendedScale f D ae af * Real.exp (-(v * lowerLogScale f D a₀ / 2)))
            (b := (Cext * D) * (D ^ (-(v / 2 : ℝ)) * Ck))
            (c := logScale D ^ 2) (d := logScale D ^ 2)
            hextProduct (le_rfl) (sq_nonneg _)
            (mul_nonneg (mul_nonneg (le_of_lt hCext_pos) hDpos.le)
              (mul_nonneg (Real.rpow_pos_of_pos hDpos _).le (le_of_lt hCk_pos)))
        _ = (Cext * Ck) * Z := by
          dsimp [Z]
          calc
            (Cext * D) * (D ^ (-(v / 2 : ℝ)) * Ck) * logScale D ^ 2
                = (Cext * Ck) * (D * D ^ (-(v / 2 : ℝ)) * logScale D ^ 2) := by ring
            _ = (Cext * Ck) * (D ^ (1 - v / 2 : ℝ) * logScale D ^ 2) := by
              rw [hprodD]
    have hX_nonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (mul_nonneg hext_nonneg (Real.exp_pos _).le) (sq_nonneg _)
    have hN : (numeratorLength f D a₀ ae af v : ℕ) = Nat.ceil X := by
      rfl
    have hNcast : (numeratorLength f D a₀ ae af v : ℝ) = (Nat.ceil X : ℝ) := by
      rw [hN]
    have hceil : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nonneg
    -- (6) `z0 ≤ Z`
    have hLog2_le_L : Real.log 2 ≤ logScale D := by
      dsimp [logScale]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hL2 : Real.log 2 ^ 2 ≤ logScale D ^ 2 := by
      simpa [pow_two] using (mul_self_le_mul_self
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hLog2_le_L)
    have hD12_le : D ^ (1 / 2 : ℝ) ≤ D ^ (1 - v / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hDone (by nlinarith [hvle])
    have hsqrtD_ge : Real.sqrt 2 ≤ D ^ (1 / 2 : ℝ) := by
      calc
        Real.sqrt 2 ≤ Real.sqrt D := Real.sqrt_le_sqrt (by linarith)
        _ = D ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow D
    have hZge : z0 ≤ Z := by
      dsimp [Z, z0]
      calc
        Real.sqrt 2 * Real.log 2 ^ 2 ≤ D ^ (1 / 2 : ℝ) * Real.log 2 ^ 2 := by
          exact mul_le_mul_of_nonneg_right hsqrtD_ge (sq_nonneg _)
        _ ≤ D ^ (1 / 2 : ℝ) * logScale D ^ 2 := by
          exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hDpos _).le
        _ ≤ D ^ (1 - v / 2 : ℝ) * logScale D ^ 2 := by
          exact mul_le_mul_of_nonneg_right hD12_le (sq_nonneg _)
    -- (7) assemble
    have h2 : 2 * (numeratorLength f D a₀ ae af v : ℝ) ≤ 2 * (X + 1) := by
      rw [hNcast]
      nlinarith [hceil]
    have hXc : 2 * X + 2 ≤ C * Z := by
      have h2X : 2 * X ≤ 2 * ((Cext * Ck) * Z) :=
        mul_le_mul_of_nonneg_left hX_le (by norm_num)
      have hz2 : (2 : ℝ) ≤ (2 / z0) * Z := by
        have hz : (2 / z0) * z0 = (2 : ℝ) := by
          field_simp [hz0_pos.ne']
        calc
          (2 : ℝ) = (2 / z0) * z0 := hz.symm
          _ ≤ (2 / z0) * Z := mul_le_mul_of_nonneg_left hZge (by positivity)
      calc
        2 * X + 2 ≤ 2 * ((Cext * Ck) * Z) + (2 / z0) * Z := by
          nlinarith [h2X, hz2]
        _ = (2 * (Cext * Ck) + 2 / z0) * Z := by ring
    have hfinal : 2 * (numeratorLength f D a₀ ae af v : ℝ) ≤ C * Z := by
      calc
        2 * (numeratorLength f D a₀ ae af v : ℝ) ≤ 2 * (X + 1) := h2
        _ = 2 * X + 2 := by ring
        _ ≤ C * Z := by
          simpa [C] using hXc
    simpa [Z, mul_assoc] using hfinal


end AnalyticRankExpDecay
