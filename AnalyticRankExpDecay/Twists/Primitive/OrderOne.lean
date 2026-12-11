module

public import AnalyticRankExpDecay.NewForms.CompletedLFunction
public import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov

import AnalyticRankExpDecay.Twists.Primitive.Entire
import Mathlib.Tactic.TypeStar

/-!
# The completed primitive twist has order at most one

We prove that the completed primitive twist `Λ*_{g,Δ}` has order at most one. Here
`Λ*_{g,Δ}(z) = c · q^{z/2} · Λ(h, k/2 + z)` with `h = (g ⊗ χ_Δ)^new` and `Λ = ModularForm.Λ`,
Mathlib's completed `L`-function, which is the Mellin transform of `F(t) = h(it)`
(`IsStrongFEPair.Λ_eq`). Cusp forms decay exponentially at `i∞`
(`CuspFormClass.exp_decay_atImInfty'` together with `CuspFormClass.exists_bound`), and the
functional equation of Mathlib's FE pair,
`F(1/x) = ε x^k G(x)` with `G(t) = (h|S)(it)` a cusp form for the conjugated arithmetic group,
gives decay `‖F t‖ ≤ C t^{-k} e^{-c/t}` at `0`. With the elementary bound
`u^a e^{-cu} ≤ exp(E (1+|a|)^p) e^{-cu/2}` (`u ≥ 1`, `p > 1`), the Mellin integral is bounded by
`K exp(K (1+‖w‖)^p)`, which gives order at most one. The proof does not use `IsFundamental Δ`.

## Main results

* `exists_norm_mellin_le`: `‖mellin F w‖ ≤ K exp(K (1+‖w‖)^p)` for `F` decaying exponentially at `0`
  and at `∞`.
* `cuspForm_imag_decay`: cusp forms decay exponentially along `i·[1, ∞)`.
* `exists_norm_Λ_le`: `‖Λ(h, w)‖ ≤ K exp(K (1+‖w‖)^p)` for every `p > 1`.
* `entireOrderAtMostOne_primitiveCentralCompletion`: `Λ*_{g,Δ}` is entire of order at most one.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open Filter Topology Set MeasureTheory Asymptotics

/-! ### Elementary bounds -/

/-- `(1 + x)^p ≤ 2^p (1 + x^p)` for `x ≥ 0`, `p ≥ 0`. -/
theorem one_add_rpow_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
  have h1 : 1 + x ≤ 2 * max 1 x := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : max 1 x ^ p ≤ 1 + x ^ p := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]; linarith [Real.one_le_rpow h hp]
    · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg hx p]
  calc (1 + x) ^ p ≤ (2 * max 1 x) ^ p := Real.rpow_le_rpow (by linarith) h1 hp
    _ = 2 ^ p * max 1 x ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ p * (1 + x ^ p) := by gcongr

/-- `a log(1+a) ≤ (1+a)^p/(p-1)` and `a ≤ (1+a)^p`, for `a ≥ 0`, `p > 1`. -/
private theorem mul_log_le_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) :
    a * Real.log (1 + a) ≤ (1 + a) ^ p / (p - 1) := by
  have hl := Real.log_le_rpow_div (x := 1 + a) (by linarith) (by linarith : 0 < p - 1)
  have h1 : a * Real.log (1 + a) ≤ a * ((1 + a) ^ (p - 1) / (p - 1)) :=
    mul_le_mul_of_nonneg_left hl ha
  have h2 : a * ((1 + a) ^ (p - 1) / (p - 1)) ≤ (1 + a) * ((1 + a) ^ (p - 1) / (p - 1)) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : (1 + a) * (1 + a) ^ (p - 1) = (1 + a) ^ p := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
  calc a * Real.log (1 + a) ≤ (1 + a) * ((1 + a) ^ (p - 1) / (p - 1)) := h1.trans h2
    _ = (1 + a) ^ p / (p - 1) := by rw [← h3]; ring

private theorem le_one_add_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) : a ≤ (1 + a) ^ p := by
  calc a ≤ 1 + a := by linarith
    _ = (1 + a) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + a) ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) hp.le

/-- `u^a e^{-cu} ≤ exp(E (1+|a|)^p) e^{-cu/2}` for `u ≥ 1`. -/
theorem exists_rpow_mul_exp_le {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (a u : ℝ), 1 ≤ u →
      u ^ a * Real.exp (-c * u) ≤ Real.exp (E * (1 + |a|) ^ p) * Real.exp (-(c / 2) * u) := by
  set E : ℝ := 1 / (p - 1) + |Real.log (2 / c)| with hE
  have hp1 : 0 < p - 1 := by linarith
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E, hE0, fun a u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  rcases le_or_gt a 0 with ha | ha
  · have h1 : u ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu ha
    have h2 : Real.exp (-c * u) ≤ Real.exp (-(c / 2) * u) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have h3 : 1 ≤ Real.exp (E * (1 + |a|) ^ p) := Real.one_le_exp (by positivity)
    calc u ^ a * Real.exp (-c * u) ≤ 1 * Real.exp (-(c / 2) * u) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ ≤ _ := by gcongr
  · rw [abs_of_pos ha]
    -- `a log u ≤ c u / 2 + E (1+a)^p`
    set y : ℝ := c * u / (2 * (a + 1)) with hy
    have hy0 : 0 < y := by positivity
    have hlogy := Real.log_le_sub_one_of_pos hy0
    have hsplit : Real.log y = Real.log u + Real.log (c / 2) - Real.log (a + 1) := by
      rw [hy, show c * u / (2 * (a + 1)) = u * (c / 2) / (a + 1) by field_simp]
      rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by positivity) (by positivity)]
    have hc2 : Real.log (c / 2) = -Real.log (2 / c) := by
      rw [← Real.log_inv, inv_div]
    have hlogu : Real.log u ≤ c * u / (2 * (a + 1)) + Real.log (a + 1) + |Real.log (2 / c)| := by
      have := neg_abs_le (Real.log (2 / c))
      have : Real.log u = Real.log y - Real.log (c / 2) + Real.log (a + 1) := by
        rw [hsplit]; ring
      rw [this, hc2]
      linarith [le_abs_self (Real.log (2 / c))]
    have hA : a * (c * u / (2 * (a + 1))) ≤ c * u / 2 := by
      rw [show a * (c * u / (2 * (a + 1))) = (c * u / 2) * (a / (a + 1)) by field_simp]
      have : a / (a + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ c * u / 2 := by positivity
      nlinarith
    have hB : a * Real.log (1 + a) ≤ (1 + a) ^ p / (p - 1) := mul_log_le_rpow ha.le hp
    have hC : a * |Real.log (2 / c)| ≤ |Real.log (2 / c)| * (1 + a) ^ p := by
      have := le_one_add_rpow ha.le hp
      nlinarith [abs_nonneg (Real.log (2 / c))]
    have key : a * Real.log u ≤ c * u / 2 + E * (1 + a) ^ p := by
      have h0 : a * Real.log u ≤
          a * (c * u / (2 * (a + 1))) + a * Real.log (1 + a) + a * |Real.log (2 / c)| := by
        have := mul_le_mul_of_nonneg_left hlogu ha.le
        rw [add_comm 1 a]; linarith
      have hEe : E * (1 + a) ^ p = (1 + a) ^ p / (p - 1) + |Real.log (2 / c)| * (1 + a) ^ p := by
        rw [hE]; ring
      linarith
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log u) a]
    linarith

/-- **Mellin transform bound.** If `‖F t‖ ≤ C e^{-ct}` for `t ≥ 1` and
`‖F t‖ ≤ C t^{-k} e^{-c/t}` for `0 < t < 1`, then `‖mellin F w‖ ≤ K exp(K (1+‖w‖)^p)`
for all `w`. -/
theorem exists_norm_mellin_le {F : ℝ → ℂ} {c C k : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (h1 : ∀ t : ℝ, 1 ≤ t → ‖F t‖ ≤ C * Real.exp (-c * t))
    (h0 : ∀ t : ℝ, 0 < t → t < 1 → ‖F t‖ ≤ C * t ^ (-k) * Real.exp (-c / t))
    {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, ‖mellin F w‖ ≤ K * Real.exp (K * (1 + ‖w‖) ^ p) := by
  obtain ⟨E, hE0, hE⟩ := exists_rpow_mul_exp_le hc hp
  set b : ℝ := c / 2 with hb
  have hb0 : 0 < b := by positivity
  set I0 : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) with hI0
  have hI0nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  set E' : ℝ := E * (2 + k) ^ p with hE'
  have hE'0 : 0 ≤ E' := by positivity
  set A : ℝ := C * Real.exp b * I0 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max A E', le_max_of_le_left hA0, fun w => ?_⟩
  set X : ℝ := (1 + ‖w‖) ^ p with hX
  have hX0 : 0 ≤ X := by positivity
  set σ := w.re with hσ
  have hσw : |σ| ≤ ‖w‖ := Complex.abs_re_le_norm w
  -- exponent bound: `(1 + |a|)^p ≤ (2+k)^p X` for `a = σ - 1` and `a = 1 + k - σ`
  have hexp : ∀ a : ℝ, |a| ≤ 1 + k + ‖w‖ → E * (1 + |a|) ^ p ≤ E' * X := by
    intro a ha
    have : 1 + |a| ≤ (2 + k) * (1 + ‖w‖) := by nlinarith [norm_nonneg w]
    have : (1 + |a|) ^ p ≤ (2 + k) ^ p * X := by
      rw [hX, ← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) this (by linarith)
    rw [hE']; nlinarith
  -- the pointwise bound
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) • F t‖ ≤
      C * Real.exp b * Real.exp (E' * X) * Real.exp (-b * t) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (w - 1).re = σ - 1 := by simp [hσ]
    rw [hre]
    rcases le_or_gt 1 t with ht1 | ht1
    · have hF := h1 t ht1
      have hh := hE (σ - 1) t ht1
      have hea := hexp (σ - 1) (by
        calc |σ - 1| ≤ |σ| + 1 := by
              have := abs_sub (σ) 1; simpa using this
          _ ≤ 1 + k + ‖w‖ := by linarith)
      have heb : 1 ≤ Real.exp b := Real.one_le_exp hb0.le
      calc t ^ (σ - 1) * ‖F t‖ ≤ t ^ (σ - 1) * (C * Real.exp (-c * t)) := by gcongr
        _ = C * (t ^ (σ - 1) * Real.exp (-c * t)) := by ring
        _ ≤ C * (Real.exp (E * (1 + |σ - 1|) ^ p) * Real.exp (-b * t)) := by
            gcongr
        _ ≤ C * (Real.exp (E' * X) * Real.exp (-b * t)) := by
            gcongr
        _ ≤ C * Real.exp b * Real.exp (E' * X) * Real.exp (-b * t) := by
            have : 0 ≤ C * (Real.exp (E' * X) * Real.exp (-b * t)) := by positivity
            nlinarith
    · have hF := h0 t ht0 ht1
      set u : ℝ := 1 / t with hu
      have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ht0]; linarith
      have hh := hE (1 + k - σ) u hu1
      have hea := hexp (1 + k - σ) (by
        calc |1 + k - σ| ≤ |1 + k| + |σ| := by
              have := abs_sub (1 + k) σ; exact this
          _ ≤ 1 + k + ‖w‖ := by rw [abs_of_nonneg (by linarith)]; linarith)
      have htu : t ^ (σ - 1) * t ^ (-k) = u ^ (1 + k - σ) := by
        rw [← Real.rpow_add ht0, hu, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
        congr 1; ring
      have hcu : -c / t = -c * u := by rw [hu]; ring
      have hexp1 : Real.exp (-(c / 2) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have hexp2 : 1 ≤ Real.exp b * Real.exp (-b * t) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      calc t ^ (σ - 1) * ‖F t‖ ≤ t ^ (σ - 1) * (C * t ^ (-k) * Real.exp (-c / t)) := by gcongr
        _ = C * (u ^ (1 + k - σ) * Real.exp (-c * u)) := by rw [← htu, hcu]; ring
        _ ≤ C * (Real.exp (E * (1 + |1 + k - σ|) ^ p) * Real.exp (-(c / 2) * u)) := by gcongr
        _ ≤ C * (Real.exp (E' * X) * 1) := by gcongr
        _ ≤ C * (Real.exp (E' * X) * (Real.exp b * Real.exp (-b * t))) := by gcongr
        _ = C * Real.exp b * Real.exp (E' * X) * Real.exp (-b * t) := by ring
  have hint : IntegrableOn
      (fun t : ℝ => C * Real.exp b * Real.exp (E' * X) * Real.exp (-b * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb0).const_mul _
  have hbound : ‖mellin F w‖ ≤ C * Real.exp b * Real.exp (E' * X) * I0 := by
    rw [mellin]
    refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt)
    · rw [integral_const_mul]
  calc ‖mellin F w‖ ≤ C * Real.exp b * Real.exp (E' * X) * I0 := hbound
    _ = A * Real.exp (E' * X) := by rw [hA]; ring
    _ ≤ max A E' * Real.exp (max A E' * X) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

/-! ### Decay of cusp forms along the imaginary axis -/

/-- A cusp form for an arithmetic group decays exponentially along `i·[1, ∞)`. -/
theorem cuspForm_imag_decay {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 ≤ k)
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ k] (f : F) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖f (UpperHalfPlane.ofComplex (Complex.I * t))‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨c, hc, hO⟩ := CuspFormClass.exp_decay_atImInfty' f
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f
  obtain ⟨C1, hC1⟩ := hO.bound
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC1
  set A' := max A 1 with hA'
  refine ⟨c, |C1| + |C0| * Real.exp (c * A'), hc, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have him : 0 < (Complex.I * t).im := by simp [ht0]
  have hτ : (UpperHalfPlane.ofComplex (Complex.I * t)).im = t := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]; simp
  have he : 0 < Real.exp (-c * t) := Real.exp_pos _
  rcases le_or_gt A t with hAt | hAt
  · have h1 := hA (UpperHalfPlane.ofComplex (Complex.I * t)) (by rw [hτ]; exact hAt)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hτ] at h1
    calc _ ≤ C1 * Real.exp (-c * t) := h1
      _ ≤ |C1| * Real.exp (-c * t) := by gcongr; exact le_abs_self _
      _ ≤ (|C1| + |C0| * Real.exp (c * A')) * Real.exp (-c * t) := by
          gcongr; nlinarith [abs_nonneg C0, Real.exp_pos (c * A')]
  · have h1 := hC0 (UpperHalfPlane.ofComplex (Complex.I * t))
    rw [hτ] at h1
    have hk' : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    have hpow : 1 ≤ t ^ ((k : ℝ) / 2) := Real.one_le_rpow ht hk'
    have h2 : ‖f (UpperHalfPlane.ofComplex (Complex.I * t))‖ ≤ |C0| := by
      refine h1.trans ?_
      calc C0 / t ^ ((k : ℝ) / 2) ≤ |C0| / t ^ ((k : ℝ) / 2) := by
            gcongr; exact le_abs_self _
        _ ≤ |C0| := div_le_self (abs_nonneg _) hpow
    have h3 : 1 ≤ Real.exp (c * A') * Real.exp (-c * t) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      have : t ≤ A' := (le_max_left A 1).trans' hAt.le
      nlinarith
    calc _ ≤ |C0| := h2
      _ ≤ |C0| * (Real.exp (c * A') * Real.exp (-c * t)) := le_mul_of_one_le_right (abs_nonneg _) h3
      _ ≤ (|C1| + |C0| * Real.exp (c * A')) * Real.exp (-c * t) := by
          nlinarith [abs_nonneg C1]

open ConjAct Pointwise in
/-- The conjugate of an arithmetic subgroup by `S` is arithmetic. (Mathlib proves this as a
private instance in `Mathlib/NumberTheory/ModularForms/LFunction.lean`.) -/
instance isArithmetic_conj_S (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] :
    Subgroup.IsArithmetic (toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ • Γ) := by
  convert Subgroup.IsArithmetic.conj Γ ↑(ModularGroup.S⁻¹)
  simp only [ModularGroup.S_inv, ← map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

attribute [local instance] newform_neZero_q

/-- `‖Λ(h, w)‖ ≤ K exp(K (1+‖w‖)^p)` for every `p > 1`. -/
theorem exists_norm_Λ_le (h : HolomorphicNewform) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ,
      ‖ModularForm.Λ (HolomorphicNewform.k_pos h) h.f w‖ ≤ K * Real.exp (K * (1 + ‖w‖) ^ p) := by
  set P := ModularForm.weakFEPair (HolomorphicNewform.k_pos h) h.f with hP
  have hΛ : ModularForm.Λ (HolomorphicNewform.k_pos h) h.f = mellin P.f :=
    (CuspForm.isStrongFEPair (HolomorphicNewform.k_pos h) h.f).Λ_eq
  have hk0 : (0 : ℤ) ≤ (h.k : ℤ) := by positivity
  obtain ⟨c1, C1, hc1, hC1, hF⟩ := cuspForm_imag_decay hk0 h.f
  obtain ⟨c2, C2, hc2, hC2, hG⟩ :=
    cuspForm_imag_decay hk0 (CuspForm.translate h.f (ModularGroup.S : GL (Fin 2) ℝ))
  set c := min c1 c2 with hc
  have hc0 : 0 < c := lt_min hc1 hc2
  set C := max C1 (‖P.ε‖ * C2) with hCdef
  have hC0 : 0 ≤ C := le_max_of_le_left hC1
  have hk : (0 : ℝ) ≤ (h.k : ℝ) := Nat.cast_nonneg _
  have h1 : ∀ t : ℝ, 1 ≤ t → ‖P.f t‖ ≤ C * Real.exp (-c * t) := by
    intro t ht
    have := hF t ht
    calc ‖P.f t‖ ≤ C1 * Real.exp (-c1 * t) := this
      _ ≤ C * Real.exp (-c * t) := by
          gcongr
          · exact le_max_left _ _
          · exact min_le_left _ _
  have h0 : ∀ t : ℝ, 0 < t → t < 1 → ‖P.f t‖ ≤ C * t ^ (-(h.k : ℝ)) * Real.exp (-c / t) := by
    intro t ht0 ht1
    set x : ℝ := 1 / t with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ ht0]; linarith
    have hfe := P.h_feq x (by simp only [Set.mem_Ioi]; linarith)
    have hxt : 1 / x = t := by rw [hx]; field_simp
    rw [hxt] at hfe
    have hGx : ‖P.g x‖ ≤ C2 * Real.exp (-c2 * x) := hG x hx1
    have hPk : P.k = (h.k : ℝ) := by simp [hP]
    have hxk : x ^ P.k = t ^ (-(h.k : ℝ)) := by
      rw [hPk, hx, one_div, Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
    rw [hfe, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), hxk]
    have hct : -c / t = -c * x := by rw [hx]; ring
    rw [hct]
    have hex : Real.exp (-c2 * x) ≤ Real.exp (-c * x) := by
      apply Real.exp_le_exp.mpr
      have : c ≤ c2 := min_le_right _ _
      nlinarith
    calc ‖P.ε‖ * t ^ (-(h.k : ℝ)) * ‖P.g x‖
        ≤ ‖P.ε‖ * t ^ (-(h.k : ℝ)) * (C2 * Real.exp (-c2 * x)) := by gcongr
      _ = (‖P.ε‖ * C2) * t ^ (-(h.k : ℝ)) * Real.exp (-c2 * x) := by ring
      _ ≤ C * t ^ (-(h.k : ℝ)) * Real.exp (-c * x) := by
          gcongr
          exact le_max_right _ _
  obtain ⟨K, hK0, hK⟩ := exists_norm_mellin_le hc0 hC0 hk h1 h0 hp
  exact ⟨K, hK0, fun w => by rw [hΛ]; exact hK w⟩

/-! ### The order bound for `Λ*` -/

/-- The completed primitive twist `Λ*_{g,Δ}` is entire of order at most one
(Iwaniec–Kowalski, Chapter 5). -/
theorem entireOrderAtMostOne_primitiveCentralCompletion (g : HolomorphicNewform) (Δ : ℤ) :
    EntireOrderAtMostOne (primitiveCentralCompletion g Δ) := by
  refine ⟨differentiable_primitiveCentralCompletion g Δ, fun ε hε => ?_⟩
  set h := primitiveTwist g Δ with hh
  set p : ℝ := 1 + ε with hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨K, hK0, hK⟩ := exists_norm_Λ_le h hp1
  set Λh := ModularForm.Λ (HolomorphicNewform.k_pos h) h.f with hΛh
  have hqn : 0 < level h := by have := h.one_le_q; simp only [level]; omega
  set q : ℝ := ((level h : ℕ) : ℝ) with hq
  have hq1 : 1 ≤ q := by simp only [hq]; exact_mod_cast hqn
  have hq0 : 0 < q := by linarith
  set kg : ℝ := (weight g : ℝ) with hkg
  have hkg0 : 0 ≤ kg := Nat.cast_nonneg _
  set c : ℂ := ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)
    with hcdef
  have hform : ∀ z : ℂ, primitiveCentralCompletion g Δ z =
      c * ((level h : ℕ) : ℂ) ^ (z / 2) * Λh ((weight g : ℂ) / 2 + z) := by
    intro z
    simp only [primitiveCentralCompletion]
    rw [← hh, integral_impExp_eq_Λ]
  set B : ℝ := Real.log q + K * (1 + kg / 2) ^ p with hB
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg hq1; positivity
  set A : ℝ := ‖c‖ * K with hA
  have hA0 : 0 ≤ A := by positivity
  have hmain : ∀ z : ℂ, ‖primitiveCentralCompletion g Δ z‖ ≤
      A * Real.exp (B * (1 + ‖z‖) ^ p) := by
    intro z
    set Y : ℝ := (1 + ‖z‖) ^ p with hY
    have hzY : ‖z‖ ≤ Y := le_one_add_rpow (norm_nonneg z) hp1
    rw [hform, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hqn]
    have hq' : q ^ (z / 2).re ≤ Real.exp (Real.log q * Y) := by
      rw [Real.rpow_def_of_pos hq0]
      apply Real.exp_le_exp.mpr
      have : (z / 2).re ≤ Y := by
        have := Complex.re_le_norm z
        simp only [Complex.div_ofNat_re]
        linarith [norm_nonneg z]
      exact mul_le_mul_of_nonneg_left this (Real.log_nonneg hq1)
    set w : ℂ := (weight g : ℂ) / 2 + z with hw
    have hwn : 1 + ‖w‖ ≤ (1 + kg / 2) * (1 + ‖z‖) := by
      have : ‖w‖ ≤ kg / 2 + ‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        have : ‖(weight g : ℂ) / 2‖ = kg / 2 := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_two]
        rw [this]
      nlinarith [norm_nonneg z]
    have hwY : (1 + ‖w‖) ^ p ≤ (1 + kg / 2) ^ p * Y := by
      rw [hY, ← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hwn hp0
    have hΛw : ‖Λh w‖ ≤ K * Real.exp (K * ((1 + kg / 2) ^ p * Y)) := by
      refine (hK w).trans ?_
      gcongr
    calc ‖c‖ * q ^ (z / 2).re * ‖Λh w‖
        ≤ ‖c‖ * Real.exp (Real.log q * Y) * (K * Real.exp (K * ((1 + kg / 2) ^ p * Y))) := by
          gcongr
      _ = A * Real.exp (B * Y) := by
          rw [hA, hB, add_mul, Real.exp_add]; ring_nf
  set K' : ℝ := max (A * Real.exp (B * 2 ^ p)) (B * 2 ^ p) with hK'
  refine ⟨K', fun z => ?_⟩
  have hY := one_add_rpow_le (norm_nonneg z) hp0
  have hpow0 : 0 ≤ ‖z‖ ^ p := by positivity
  calc ‖primitiveCentralCompletion g Δ z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ p) := hmain z
    _ ≤ A * Real.exp (B * (2 ^ p * (1 + ‖z‖ ^ p))) := by gcongr
    _ = A * Real.exp (B * 2 ^ p) * Real.exp (B * 2 ^ p * ‖z‖ ^ p) := by
        rw [show B * (2 ^ p * (1 + ‖z‖ ^ p)) = B * 2 ^ p + B * 2 ^ p * ‖z‖ ^ p by ring,
          Real.exp_add]; ring
    _ ≤ K' * Real.exp (K' * ‖z‖ ^ p) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

end AnalyticRankExpDecay
