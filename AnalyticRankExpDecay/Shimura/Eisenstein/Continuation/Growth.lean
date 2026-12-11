module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Analytic

/-!
# Growth bounds `B exp(c (1 + ‖s‖)^a)` on vertical strips

`PolyExp T f` says `f s ≤ B exp(c (1 + ‖s‖)^a)` on `|Re s| ≤ T`, with `B, c, a ≥ 0`. The class is
closed under sums, products of nonnegative functions and domination, and contains the powers
`(1 + ‖s‖)^m`; at the end a `PolyExp` bound is converted into the shape `B exp(‖s‖^A)` of
`eis_continuation`.

## Main results

* `PolyExp`, `PolyExp.of_le`, `PolyExp.const`, `PolyExp.add`, `PolyExp.mul`: the class and its
  closure properties.
* `PolyExp.to_exp_rpow`: conversion to `B exp(‖s‖^A)`.
* `PolyExp.bounded_on_ball`: a `PolyExp` function is bounded on balls inside the strip.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Eisenstein

/-- `f s ≤ B exp(c (1 + ‖s‖)^a)` on the strip `|Re s| ≤ T`. -/
def PolyExp (T : ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ B c a : ℝ, 0 ≤ B ∧ 0 ≤ c ∧ 0 ≤ a ∧
    ∀ s : ℂ, |s.re| ≤ T → f s ≤ B * Real.exp (c * (1 + ‖s‖) ^ a)

namespace PolyExp

variable {T : ℝ} {f g : ℂ → ℝ}

theorem one_add_rpow_mono {x a b : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) : (1 + x) ^ a ≤ (1 + x) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) hab

theorem of_le (hg : PolyExp T g) (h : ∀ s : ℂ, |s.re| ≤ T → f s ≤ g s) : PolyExp T f := by
  obtain ⟨B, c, a, hB, hc, ha, hb⟩ := hg
  exact ⟨B, c, a, hB, hc, ha, fun s hs => (h s hs).trans (hb s hs)⟩

theorem const (C : ℝ) : PolyExp T (fun _ => C) :=
  ⟨max C 0, 0, 0, le_max_right _ _, le_rfl, le_rfl, fun s _ => by simp⟩

theorem expForm {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    PolyExp T (fun s => Real.exp (c * (1 + ‖s‖) ^ a)) :=
  ⟨1, c, a, zero_le_one, hc, ha, fun s _ => by simp⟩

theorem add (hf : PolyExp T f) (hg : PolyExp T g) : PolyExp T (fun s => f s + g s) := by
  obtain ⟨B, c, a, hB, hc, ha, hb⟩ := hf
  obtain ⟨B', c', a', hB', hc', ha', hb'⟩ := hg
  refine ⟨B + B', c + c', a + a', by positivity, by positivity, by positivity, fun s hs => ?_⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  have e1 : Real.exp (c * (1 + ‖s‖) ^ a) ≤ Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) := by
    refine Real.exp_le_exp.2 (mul_le_mul (by linarith) (one_add_rpow_mono hx (by linarith))
      (Real.rpow_nonneg (by linarith) _) (by linarith))
  have e2 : Real.exp (c' * (1 + ‖s‖) ^ a') ≤ Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) := by
    refine Real.exp_le_exp.2 (mul_le_mul (by linarith) (one_add_rpow_mono hx (by linarith))
      (Real.rpow_nonneg (by linarith) _) (by linarith))
  calc f s + g s ≤ B * Real.exp (c * (1 + ‖s‖) ^ a) + B' * Real.exp (c' * (1 + ‖s‖) ^ a') :=
        add_le_add (hb s hs) (hb' s hs)
    _ ≤ B * Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) +
          B' * Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hB) (mul_le_mul_of_nonneg_left e2 hB')
    _ = (B + B') * Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) := by ring

theorem mul (hf : PolyExp T f) (hg : PolyExp T g) (hg0 : ∀ s, 0 ≤ g s) :
    PolyExp T (fun s => f s * g s) := by
  obtain ⟨B, c, a, hB, hc, ha, hb⟩ := hf
  obtain ⟨B', c', a', hB', hc', ha', hb'⟩ := hg
  refine ⟨B * B', c + c', a + a', by positivity, by positivity, by positivity, fun s hs => ?_⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  have h1 : c * (1 + ‖s‖) ^ a ≤ c * (1 + ‖s‖) ^ (a + a') :=
    mul_le_mul_of_nonneg_left (one_add_rpow_mono hx (by linarith)) hc
  have h2 : c' * (1 + ‖s‖) ^ a' ≤ c' * (1 + ‖s‖) ^ (a + a') :=
    mul_le_mul_of_nonneg_left (one_add_rpow_mono hx (by linarith)) hc'
  calc f s * g s ≤ (B * Real.exp (c * (1 + ‖s‖) ^ a)) * (B' * Real.exp (c' * (1 + ‖s‖) ^ a')) :=
        mul_le_mul (hb s hs) (hb' s hs) (hg0 s) (by positivity)
    _ = B * B' * Real.exp (c * (1 + ‖s‖) ^ a + c' * (1 + ‖s‖) ^ a') := by
        rw [Real.exp_add]; ring
    _ ≤ B * B' * Real.exp ((c + c') * (1 + ‖s‖) ^ (a + a')) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        linarith

/-- `(1 + ‖s‖)^m`, `m ≥ 0`. -/
theorem one_add_norm_rpow {m : ℝ} (hm : 0 ≤ m) : PolyExp T (fun s => (1 + ‖s‖) ^ m) := by
  refine ⟨1, m, 1, zero_le_one, hm, zero_le_one, fun s _ => ?_⟩
  have hx : 0 < 1 + ‖s‖ := by positivity
  change (1 + ‖s‖) ^ m ≤ 1 * Real.exp (m * (1 + ‖s‖) ^ (1 : ℝ))
  rw [Real.rpow_one, one_mul, Real.rpow_def_of_pos hx]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_le_sub_one_of_pos hx
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hm

/-- Conversion to the shape `B exp(‖s‖^A)`, with any `A ≥ a + 1` for `PolyExp`'s `a`. -/
theorem to_exp_rpow (hf : PolyExp T f) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ B : ℝ, 0 ≤ B ∧
      ∀ s : ℂ, |s.re| ≤ T → f s ≤ B * Real.exp (‖s‖ ^ A) := by
  obtain ⟨B, c, a, hB, hc, ha, hb⟩ := hf
  obtain ⟨K, hK, hKb⟩ := exists_mul_one_add_rpow_le a c ha hc
  refine ⟨a + 1, by linarith, fun A hA => ⟨B * Real.exp (K + 1), by positivity, fun s hs => ?_⟩⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  have h1 := hKb ‖s‖ hx
  have h2 : ‖s‖ ^ (a + 1) ≤ 1 + ‖s‖ ^ A := by
    rcases le_total 1 ‖s‖ with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h hA
      have : 0 ≤ ‖s‖ ^ A := Real.rpow_nonneg hx _
      linarith
    · have := Real.rpow_le_one hx h (by linarith : (0 : ℝ) ≤ a + 1)
      have : 0 ≤ ‖s‖ ^ A := Real.rpow_nonneg hx _
      linarith
  calc f s ≤ B * Real.exp (c * (1 + ‖s‖) ^ a) := hb s hs
    _ ≤ B * Real.exp ((K + 1) + ‖s‖ ^ A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB
    _ = B * Real.exp (K + 1) * Real.exp (‖s‖ ^ A) := by rw [Real.exp_add]; ring

/-- On a ball `‖s‖ ≤ R` inside the strip, a `PolyExp` function is bounded by a constant. -/
theorem bounded_on_ball (hf : PolyExp T f) : ∃ M : ℝ → ℝ, ∀ R : ℝ, ∀ s : ℂ, |s.re| ≤ T →
    ‖s‖ ≤ R → f s ≤ M R := by
  obtain ⟨B, c, a, hB, hc, ha, hb⟩ := hf
  refine ⟨fun R => B * Real.exp (c * (1 + R) ^ a), fun R s hs hR => (hb s hs).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ha) hc


end PolyExp

/-- `exp(1 + (1 + ‖s‖)^a)` is `PolyExp`. -/
theorem polyExp_exp_one_add {T a : ℝ} (ha : 0 ≤ a) :
    PolyExp T (fun s => Real.exp (1 + (1 + ‖s‖) ^ a)) := by
  refine ⟨Real.exp 1, 1, a, by positivity, zero_le_one, ha, fun s _ => ?_⟩
  rw [one_mul, ← Real.exp_add]


end AnalyticRankExpDecay.Shimura.Eisenstein

end

end
