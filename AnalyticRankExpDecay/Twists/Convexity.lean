/- Parts of this file are adapted from tomdif/RamanujanLean
(`RamanujanTau/HeckeConvexGeneral/{Convex,Hecke}.lean`, commit f80eda88, MIT License). -/
module

public import AnalyticRankExpDecay.NewForms.CompletedLFunction

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.PhragmenLindelof
import AnalyticRankExpDecay.NewForms.DirichletSeries
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma

/-!
# The convexity bound for primitive quadratic twists

We prove the convexity bound: for fundamental `Δ` and `η > 0`,
`|L(σ + it, g ⊗ χ_Δ)| ≪_{g,Δ,η} (1 + |t|)^{1 - σ + η}` for `0 ≤ σ ≤ 1`, by the
Phragmén–Lindelöf principle.

Write `k` for the weight, `h = (g ⊗ χ_Δ)^new`, `q = q_h`, `Λ = Λ(h, ·)` for Mathlib's completed
`L`-function (`ModularForm.Λ`), and `W(u) = (2π)^u Γ(u)⁻¹ Λ(u)` for the unnormalized
`L`-function, so that `L(s, g ⊗ χ_Δ) = W(s + (k-1)/2)`. Fix `0 < ε ≤ 1/4`,
`a = (k-1)/2 - ε`, `b = (k+1)/2 + ε`, and the Phragmén–Lindelöf function
`F(u) = W(u) Γ((u+2)/2) / Γ((2b+2-u)/2)` (the shift by `2` in the `Γ`-factors makes the argument
cover `k = 2`):

* right edge `Re u = b`: `(2b+2-u)/2 = conj((u+2)/2)`, so `‖F(u)‖ = ‖W(u)‖ ≤ D` (the Dirichlet
  series with `|λ_h(n)| ≤ d(n)`, `unitaryL_bounded_of_gt`);
* left edge `Re u = a`: the functional equation `Λ*(z) = ε Λ*(-z)` with `|ε| = 1`
  (`primitiveRootNumber_eq_one_or_eq_neg_one`) gives `‖Λ(u)‖ = q^{k/2 - Re u} ‖Λ(k-u)‖`, and the
  `Γ`-ratio bounds of `AnalyticRankExpDecay.PhragmenLindelof` give `‖F(u)‖ ≤ 8 e^{20} q D`;
* inside, `‖F(u)‖ ≪ e^{2π|Im u|}`, so the Phragmén–Lindelöf principle bounds `F` on the strip, and
  the `Γ`-ratio bound turns this into `‖W(u)‖ ≪ (1+|Im u|)^{b - Re u}`.

## Main results

* `norm_Λ_functional_equation`: `‖Λ(h, u)‖ = q^{k/2 - Re u} ‖Λ(h, k - u)‖`.
* `phragmenLindelofAux_right`, `phragmenLindelofAux_left`, `exists_norm_phragmenLindelofAux_le`: the
  edge bounds and the Phragmén–Lindelöf bound for `F` on the closed strip `a ≤ Re u ≤ b`.
* `RamanujanPetersson.exists_norm_twistL_le`: the convexity bound.

## References

* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53, American Mathematical Society, Providence, RI, 2004, Ch. 5.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology Set MeasureTheory AnalyticRankExpDecay.Stirling AnalyticRankExpDecay.PhragmenLindelof

attribute [local instance] newform_neZero_q

/-! ### Elementary lemmas -/

/-- `1/Γ(w) ≪ e^{π|Im w|}` uniformly for `0 ≤ Re w ≤ R`. -/
lemma exists_norm_inv_Gamma_le_strip (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ R →
    ‖(Complex.Gamma w)⁻¹‖ ≤ C * Real.exp (Real.pi * |w.im|) := by
  obtain ⟨C1, hC1, h1⟩ := PhragmenLindelof.exists_norm_inv_Gamma_le (A := 1 / 2) (by norm_num)
  have hc : Continuous fun w : ℂ => (Complex.Gamma w)⁻¹ := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (|R| + 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C1 M, le_max_of_le_left hC1, fun w h0 hR => ?_⟩
  have he : 1 ≤ Real.exp (Real.pi * |w.im|) := Real.one_le_exp (by positivity)
  rcases le_or_gt 1 |w.im| with hi | hi
  · calc ‖(Complex.Gamma w)⁻¹‖ ≤ C1 * Real.exp (Real.pi * |w.im|) := h1 w (by linarith) hi
      _ ≤ max C1 M * Real.exp (Real.pi * |w.im|) := by gcongr; exact le_max_left _ _
  · have hw : w ∈ Metric.closedBall (0 : ℂ) (|R| + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_nonneg h0]; linarith [le_abs_self R]
    have := hM w hw
    have hM0 : 0 ≤ M := (norm_nonneg _).trans this
    calc ‖(Complex.Gamma w)⁻¹‖ ≤ M := this
      _ ≤ max C1 M := le_max_right _ _
      _ ≤ max C1 M * Real.exp (Real.pi * |w.im|) := le_mul_of_one_le_right (by positivity) he

lemma norm_two_pi_cpow (s : ℂ) : ‖(2 * Real.pi : ℂ) ^ s‖ = (2 * Real.pi) ^ s.re := by
  have h : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- `Λ(h, ·)` is bounded on every vertical strip. -/
theorem exists_norm_Λ_le_of_mem_strip (h : HolomorphicNewform) (a b : ℝ) :
    ∃ L : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖ModularForm.Λ (HolomorphicNewform.k_pos h) h.f s‖ ≤ L := by
  set F : ℝ → ℂ := fun t => h.f (UpperHalfPlane.ofComplex (Complex.I * t))
  have hconv : ∀ s : ℂ, MellinConvergent F s := fun s =>
    ((CuspForm.isStrongFEPair (HolomorphicNewform.k_pos h) h.f).hasMellin s).1
  set L := (∫ t in Ioi (0:ℝ), ‖(t : ℂ) ^ ((a : ℂ) - 1) • F t‖) +
    ∫ t in Ioi (0:ℝ), ‖(t : ℂ) ^ ((b : ℂ) - 1) • F t‖ with hL
  refine ⟨L, fun s h1 h2 => ?_⟩
  rw [CuspForm.Λ_eq_mellin, mellin]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hia := (hconv a).norm
  have hib := (hconv b).norm
  rw [hL, ← integral_add hia hib]
  refine setIntegral_mono_on (hconv s).norm (hia.add hib) measurableSet_Ioi fun t ht => ?_
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_or_gt t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h (show a - 1 ≤ s.re - 1 by linarith)
    linarith [Real.rpow_pos_of_pos ht (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h.le (show s.re - 1 ≤ b - 1 by linarith)
    linarith [Real.rpow_pos_of_pos ht (a - 1)]

/-! ### The unnormalized `L`-function -/

/-- `W(u) = (2π)^u Γ(u)⁻¹ Λ(h, u)`. -/
noncomputable def classicalL (h : HolomorphicNewform) (u : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ u * (Complex.Gamma u)⁻¹ * ModularForm.Λ (HolomorphicNewform.k_pos h) h.f u

theorem unitaryL_eq_classicalL (h : HolomorphicNewform) (s : ℂ) :
    unitaryL h s = classicalL h (s + ((h.k : ℂ) - 1) / 2) := by
  simp only [unitaryL, classicalL, integral_impExp_eq_Λ, div_eq_mul_inv, weight]

theorem classicalL_differentiable (h : HolomorphicNewform) : Differentiable ℂ (classicalL h) := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hp : Differentiable ℂ (fun u : ℂ => (2 * Real.pi : ℂ) ^ u) := fun u =>
    (differentiableAt_id.const_cpow (Or.inl h2π))
  have hΓ : Differentiable ℂ (fun u : ℂ => (Complex.Gamma u)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma
  exact (hp.mul hΓ).mul (CuspForm.differentiable_Λ _ _)

theorem classicalL_bounded_right (hRP : RamanujanPetersson) (h : HolomorphicNewform) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℂ, ((h.k : ℝ) + 1) / 2 + ε ≤ u.re → ‖classicalL h u‖ ≤ D := by
  obtain ⟨D, hD0, hD⟩ := unitaryL_bounded_of_gt hRP h (σ0 := 1 + ε) (by linarith)
  refine ⟨D, hD0, fun u hu => ?_⟩
  have := hD (u - ((h.k : ℂ) - 1) / 2) (by simp; linarith)
  rwa [unitaryL_eq_classicalL, sub_add_cancel] at this

/-- `W(u) Γ(u) = (2π)^u Λ(u)`. -/
private theorem Λ_eq_classicalL (h : HolomorphicNewform) {u : ℂ} (hu : Complex.Gamma u ≠ 0) :
    ModularForm.Λ (HolomorphicNewform.k_pos h) h.f u =
      (2 * Real.pi : ℂ) ^ (-u) * Complex.Gamma u * classicalL h u := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hp : (2 * Real.pi : ℂ) ^ (-u) * (2 * Real.pi : ℂ) ^ u = 1 := by
    rw [← Complex.cpow_add _ _ h2π, neg_add_cancel, Complex.cpow_zero]
  simp only [classicalL]
  have e := mul_inv_cancel₀ hu
  linear_combination (-(ModularForm.Λ (HolomorphicNewform.k_pos h) h.f u)) * hp -
    (ModularForm.Λ (HolomorphicNewform.k_pos h) h.f u) * ((2 * Real.pi : ℂ) ^ (-u) *
      (2 * Real.pi : ℂ) ^ u) * e

/-! ### The functional equation in norm form -/

/-- `‖Λ(h, u)‖ = q^{k/2 - Re u} ‖Λ(h, k - u)‖` for `h = (g ⊗ χ_Δ)^new`. -/
theorem norm_Λ_functional_equation (g : HolomorphicNewform) {Δ : ℤ} (u : ℂ) :
    ‖ModularForm.Λ (HolomorphicNewform.k_pos (primitiveTwist g Δ)) (primitiveTwist g Δ).f u‖ =
      ((level (primitiveTwist g Δ) : ℕ) : ℝ) ^ (((primitiveTwist g Δ).k : ℝ) / 2 - u.re) *
      ‖ModularForm.Λ (HolomorphicNewform.k_pos (primitiveTwist g Δ)) (primitiveTwist g Δ).f
        (((primitiveTwist g Δ).k : ℂ) - u)‖ := by
  set h := primitiveTwist g Δ with hh
  set Λh := ModularForm.Λ (HolomorphicNewform.k_pos h) h.f
  have hw : weight h = weight g := weight_primitiveTwist g _
  have hkg : ((weight g : ℕ) : ℂ) = (h.k : ℂ) := by rw [← hw]; rfl
  set q : ℝ := ((level h : ℕ) : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    have := h.one_le_q; simp only [q, level]; exact_mod_cast this
  have hq : 0 < q := by linarith
  have hqn : 0 < level h := by have := h.one_le_q; simp only [level]; omega
  set c : ℂ := ((2 * Real.pi : ℂ) ^ ((h.k : ℂ) / 2)) / Complex.Gamma ((h.k : ℂ) / 2)
  have hc0 : 0 < ‖c‖ := by
    rw [norm_pos_iff]
    refine div_ne_zero ?_ ?_
    · refine (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_).mpr
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have := h.two_le_k
      intro h0
      have := congrArg Complex.re h0
      simp at this
      omega
    · apply Complex.Gamma_ne_zero_of_re_pos
      have := h.two_le_k
      simp
      omega
  have hform : ∀ z : ℂ, primitiveCentralCompletion g Δ z =
      c * ((level h : ℕ) : ℂ) ^ (z / 2) * Λh ((h.k : ℂ) / 2 + z) := by
    intro z
    simp only [primitiveCentralCompletion]
    rw [← hh, integral_impExp_eq_Λ, hkg]
  set z : ℂ := u - (h.k : ℂ) / 2
  have hFE := primitiveCentralCompletion_eq_primitiveRootNumber_mul g Δ z
  have hε : ‖primitiveRootNumber g Δ‖ = 1 := by
    rcases primitiveRootNumber_eq_one_or_eq_neg_one g Δ with h1 | h1 <;> simp [h1]
  have hn := congrArg norm hFE
  rw [norm_mul, hε, one_mul, hform, hform, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos hqn, Complex.norm_natCast_cpow_of_pos hqn] at hn
  have e1 : (h.k : ℂ) / 2 + z = u := by simp only [z]; ring
  have e2 : (h.k : ℂ) / 2 + -z = (h.k : ℂ) - u := by simp only [z]; ring
  rw [e1, e2] at hn
  have hre : (z / 2).re = (u.re - (h.k : ℝ) / 2) / 2 := by simp [z]
  have hre' : (-z / 2).re = -((u.re - (h.k : ℝ) / 2) / 2) := by simp [z]; ring
  rw [hre, hre'] at hn
  set r : ℝ := (u.re - (h.k : ℝ) / 2) / 2
  set A := q ^ r
  set B := q ^ (-r)
  have e3 : A * B = 1 := by
    simp only [A, B]; rw [← Real.rpow_add hq]; simp
  have e4 : B * B = q ^ ((h.k : ℝ) / 2 - u.re) := by
    simp only [B]; rw [← Real.rpow_add hq]; congr 1; simp only [r]; ring
  have key : ‖c‖ * ‖Λh u‖ = ‖c‖ * (q ^ ((h.k : ℝ) / 2 - u.re) * ‖Λh ((h.k : ℂ) - u)‖) := by
    linear_combination B * hn - ‖c‖ * ‖Λh u‖ * e3 + ‖c‖ * ‖Λh ((h.k : ℂ) - u)‖ * e4
  exact mul_left_cancel₀ hc0.ne' key

/-! ### The Phragmén–Lindelöf function -/

/-- `F(u) = W(u) Γ((u+2)/2) / Γ((2b+2-u)/2)`. -/
noncomputable def phragmenLindelofAux (h : HolomorphicNewform) (b : ℝ) (u : ℂ) : ℂ :=
  classicalL h u * Complex.Gamma ((u + 2) / 2) *
    (Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2))⁻¹

@[simp] lemma re_conj_div_two (s : ℂ) : (starRingEnd ℂ (s / 2)).re = s.re / 2 := by
  rw [map_div₀, map_ofNat]; simp

/-- `(2b+2-u)/2 = conj((u+2)/2) + (b - Re u)`. -/
lemma sub_div_two_eq_conj_add (b : ℝ) (u : ℂ) :
    (((2 * b + 2 : ℝ) : ℂ) - u) / 2 = starRingEnd ℂ ((u + 2) / 2) + ((b - u.re : ℝ) : ℂ) := by
  rw [map_div₀, map_add, map_ofNat]
  apply Complex.ext <;> simp; ring

/-- `k - u = conj u + (k - 2 Re u)`. -/
lemma natCast_sub_eq_conj_add (K : ℕ) (s : ℂ) :
    (K : ℂ) - s = starRingEnd ℂ s + (((K : ℝ) - 2 * s.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

theorem phragmenLindelofAux_differentiableOn (h : HolomorphicNewform) (b : ℝ) :
    DifferentiableOn ℂ (phragmenLindelofAux h b) {u : ℂ | -1 < u.re} := by
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu
  have hG : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma ((u + 2) / 2)) u := by
    refine (Complex.differentiableAt_Gamma ((u + 2) / 2) fun m hm => ?_).comp u
      ((differentiableAt_id.add_const (2 : ℂ)).div_const (2 : ℂ))
    have := congrArg Complex.re hm; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hG2 : DifferentiableAt ℂ
      (fun u : ℂ => (Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2))⁻¹) u := by
    have := (Complex.differentiable_one_div_Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2)).comp u
      (((differentiableAt_const _).sub differentiableAt_id).div_const (2 : ℂ))
    simpa [Function.comp_def] using this
  unfold phragmenLindelofAux
  exact (((classicalL_differentiable h u).mul hG).mul hG2).differentiableWithinAt

/-! ### Edge bounds -/

/-- **Right edge** `Re u = b`. -/
theorem phragmenLindelofAux_right (h : HolomorphicNewform) {ε D : ℝ} (hε0 : 0 < ε)
    (hD : ∀ z : ℂ, ((h.k : ℝ) + 1) / 2 + ε ≤ z.re → ‖classicalL h z‖ ≤ D) {u : ℂ}
    (hu : u.re = ((h.k : ℝ) + 1) / 2 + ε) :
    ‖phragmenLindelofAux h (((h.k : ℝ) + 1) / 2 + ε) u‖ ≤ D := by
  set b := ((h.k : ℝ) + 1) / 2 + ε with hb
  have hc : (((2 * b + 2 : ℝ) : ℂ) - u) / 2 = starRingEnd ℂ ((u + 2) / 2) := by
    rw [sub_div_two_eq_conj_add, hu]; simp
  have hk0 : (0 : ℝ) ≤ h.k := Nat.cast_nonneg _
  have hG0 : Complex.Gamma ((u + 2) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp; linarith
  have hrat : ‖Complex.Gamma ((u + 2) / 2) *
      (Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2))⁻¹‖ = 1 := by
    rw [hc, norm_mul, norm_inv, PhragmenLindelof.norm_Gamma_conj,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hG0)]
  unfold phragmenLindelofAux
  rw [mul_assoc, norm_mul, hrat, mul_one]
  exact hD u hu.ge

/-- **Left edge** `Re u = a`, through the functional equation. -/
theorem phragmenLindelofAux_left (g : HolomorphicNewform) {Δ : ℤ} {ε D : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 4)
    (hD : ∀ z : ℂ, (((primitiveTwist g Δ).k : ℝ) + 1) / 2 + ε ≤ z.re →
      ‖classicalL (primitiveTwist g Δ) z‖ ≤ D) {u : ℂ}
    (hu : u.re = (((primitiveTwist g Δ).k : ℝ) - 1) / 2 - ε) :
    ‖phragmenLindelofAux (primitiveTwist g Δ) ((((primitiveTwist g Δ).k : ℝ) + 1) / 2 + ε) u‖ ≤
      8 * Real.exp 20 * ((level (primitiveTwist g Δ) : ℕ) : ℝ) * D := by
  set h := primitiveTwist g Δ with hh
  set k : ℝ := (h.k : ℝ) with hk
  set b := (k + 1) / 2 + ε with hb
  set θ : ℝ := 1 + 2 * ε with hθ
  set q : ℝ := ((level h : ℕ) : ℝ) with hq
  set Λh := ModularForm.Λ (HolomorphicNewform.k_pos h) h.f with hΛh
  have hk2 : (2 : ℝ) ≤ k := by simp only [hk]; exact_mod_cast h.two_le_k
  have hq1 : (1 : ℝ) ≤ q := by
    have := h.one_le_q; simp only [hq, level]; exact_mod_cast this
  have hua : 1 / 4 ≤ u.re := by rw [hu]; linarith
  have hπ1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- nonvanishing
  have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hku_re : ((h.k : ℂ) - u).re = k - u.re := by simp [hk]
  have hΓku : Complex.Gamma ((h.k : ℂ) - u) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hku_re, hu]; linarith)
  -- `‖W(u)‖` through the functional equation
  have hΛ := norm_Λ_functional_equation g (Δ := Δ) u
  rw [← hh, ← hΛh] at hΛ
  have hΛk := Λ_eq_classicalL h hΓku
  rw [← hΛh] at hΛk
  set P : ℝ := (2 * Real.pi) ^ u.re * (2 * Real.pi) ^ (-(k - u.re)) with hP
  set Q : ℝ := q ^ (k / 2 - u.re) with hQ
  set X1 : ℝ := ‖Complex.Gamma ((h.k : ℂ) - u)‖ * ‖Complex.Gamma u‖⁻¹ with hX1
  have hWu : ‖classicalL h u‖ = P * Q * X1 * ‖classicalL h ((h.k : ℂ) - u)‖ := by
    have e : ‖classicalL h u‖ = (2 * Real.pi) ^ u.re * ‖Complex.Gamma u‖⁻¹ * ‖Λh u‖ := by
      simp only [classicalL, norm_mul, norm_inv, norm_two_pi_cpow, hΛh]
    rw [e, hΛ, hΛk, norm_mul, norm_mul, norm_two_pi_cpow]
    have : (-((h.k : ℂ) - u)).re = -(k - u.re) := by simp [hk]
    rw [this]
    simp only [hP, hQ, hX1, hk]
    ring
  have hPle : P ≤ 1 := by
    rw [hP, ← Real.rpow_add (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos hπ1
    rw [hu]; linarith
  have hP0 : 0 ≤ P := by positivity
  have hQle : Q ≤ q := by
    rw [hQ]
    calc q ^ (k / 2 - u.re) ≤ q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by rw [hu]; linarith)
      _ = q := Real.rpow_one q
  have hQ0 : 0 ≤ Q := by positivity
  -- the first `Γ`-ratio: `‖Γ(k-u)‖ / ‖Γ(u)‖ ≤ 2 e^{10} ‖u+1‖^θ`
  have hconj : (h.k : ℂ) - u = starRingEnd ℂ u + (θ : ℂ) := by
    rw [natCast_sub_eq_conj_add, hu, hθ, hk]; congr 1; push_cast; ring
  have hX1le : X1 ≤ 2 * Real.exp 10 * ‖u + 1‖ ^ θ := by
    have hz1 : 1 ≤ (starRingEnd ℂ (u + 1)).re := by simp; linarith
    have I1 := Stirling.norm_Gamma_add_le hz1 1 (θ := θ) (by positivity)
      (by rw [hθ]; push_cast; linarith)
    have e1 : starRingEnd ℂ (u + 1) + (θ : ℂ) = ((h.k : ℂ) - u) + 1 := by
      rw [hconj, map_add, map_one]; ring
    rw [e1, PhragmenLindelof.norm_Gamma_conj, Complex.norm_conj] at I1
    have hf2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at I1
    have hku0 : (h.k : ℂ) - u ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; rw [hku_re] at this; simp at this; linarith
    have hu0 : u ≠ 0 := by intro h0; rw [h0] at hua; simp at hua; linarith
    rw [Complex.Gamma_add_one _ hku0, Complex.Gamma_add_one _ hu0, norm_mul, norm_mul] at I1
    have hnu : ‖u‖ ≤ ‖(h.k : ℂ) - u‖ := by
      rw [hconj, ← Complex.norm_conj u]
      exact Stirling.norm_le_norm_add_ofReal (by simp; linarith) (by positivity)
    have hku_pos : 0 < ‖(h.k : ℂ) - u‖ := norm_pos_iff.2 hku0
    have hGu_pos : 0 < ‖Complex.Gamma u‖ := norm_pos_iff.2 hΓu
    have hpow0 : 0 ≤ ‖u + 1‖ ^ θ := by positivity
    have key : ‖Complex.Gamma ((h.k : ℂ) - u)‖ ≤ 2 * Real.exp 10 * ‖u + 1‖ ^ θ *
        ‖Complex.Gamma u‖ := by
      have h3 : ‖(h.k : ℂ) - u‖ * ‖Complex.Gamma ((h.k : ℂ) - u)‖ ≤
          ‖(h.k : ℂ) - u‖ * (2 * Real.exp 10 * ‖u + 1‖ ^ θ * ‖Complex.Gamma u‖) := by
        calc ‖(h.k : ℂ) - u‖ * ‖Complex.Gamma ((h.k : ℂ) - u)‖
            ≤ 2 * Real.exp 10 * ‖u + 1‖ ^ θ * (‖u‖ * ‖Complex.Gamma u‖) := I1
          _ ≤ 2 * Real.exp 10 * ‖u + 1‖ ^ θ * (‖(h.k : ℂ) - u‖ * ‖Complex.Gamma u‖) := by
              gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h3 hku_pos
    rw [hX1, mul_inv_le_iff₀ hGu_pos]
    exact key
  -- the second `Γ`-ratio
  set B : ℝ := ‖Complex.Gamma ((u + 2) / 2)‖ with hB
  set W' : ℝ := ‖Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2)‖ with hW'
  have hz2 : 1 ≤ (starRingEnd ℂ ((u + 2) / 2)).re := by
    rw [re_conj_div_two]; simp; linarith
  have I2 := Stirling.norm_Gamma_mul_rpow_le_add hz2 (θ := θ) (by positivity)
  have e2 : starRingEnd ℂ ((u + 2) / 2) + (θ : ℂ) = (((2 * b + 2 : ℝ) : ℂ) - u) / 2 := by
    rw [sub_div_two_eq_conj_add b u, hu, hb, hθ]; congr 1; push_cast; ring
  rw [e2, PhragmenLindelof.norm_Gamma_conj, Complex.norm_conj] at I2
  have hW'pos : 0 < W' := by
    rw [hW', norm_pos_iff]
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.div_ofNat_re,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Nat.ofNat_pos,
      div_pos_iff_of_pos_right, sub_pos]
    rw [hu]; linarith
  have hX2 : B * W'⁻¹ * ‖(u + 2) / 2‖ ^ θ ≤ Real.exp 10 := by
    rw [mul_comm B, mul_assoc, inv_mul_le_iff₀ hW'pos]; linarith
  have hN : ‖u + 1‖ ^ θ ≤ 4 * ‖(u + 2) / 2‖ ^ θ := by
    have h12 : ‖u + 1‖ ≤ 2 * ‖(u + 2) / 2‖ := by
      rw [norm_div, Complex.norm_two, mul_div_cancel₀ _ two_ne_zero]
      have : u + 2 = (u + 1) + ((1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Stirling.norm_le_norm_add_ofReal (by simp; linarith) (by norm_num)
    calc ‖u + 1‖ ^ θ ≤ (2 * ‖(u + 2) / 2‖) ^ θ :=
          Real.rpow_le_rpow (norm_nonneg _) h12 (by positivity)
      _ = 2 ^ θ * ‖(u + 2) / 2‖ ^ θ := Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ 4 * ‖(u + 2) / 2‖ ^ θ := by
          gcongr
          calc (2 : ℝ) ^ θ ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hθ]; linarith)
            _ = 4 := by norm_num
  have hX2pos : 0 ≤ B * W'⁻¹ := by positivity
  have hX12 : X1 * (B * W'⁻¹) ≤ 8 * Real.exp 20 := by
    have e20 : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
    calc X1 * (B * W'⁻¹) ≤ (2 * Real.exp 10 * (4 * ‖(u + 2) / 2‖ ^ θ)) * (B * W'⁻¹) := by
          gcongr; exact hX1le.trans (by gcongr)
      _ = 8 * Real.exp 10 * (B * W'⁻¹ * ‖(u + 2) / 2‖ ^ θ) := by ring
      _ ≤ 8 * Real.exp 10 * Real.exp 10 := by gcongr
      _ = 8 * Real.exp 20 := by rw [e20]; ring
  have hX10 : 0 ≤ X1 := by positivity
  have hWk : ‖classicalL h ((h.k : ℂ) - u)‖ ≤ D := hD _ (by rw [hku_re, hu]; linarith)
  have hF : ‖phragmenLindelofAux h b u‖ = ‖classicalL h u‖ * (B * W'⁻¹) := by
    simp only [phragmenLindelofAux, norm_mul, norm_inv, hB, hW']; ring
  rw [hF, hWu]
  calc P * Q * X1 * ‖classicalL h ((h.k : ℂ) - u)‖ * (B * W'⁻¹)
      = P * Q * (X1 * (B * W'⁻¹)) * ‖classicalL h ((h.k : ℂ) - u)‖ := by ring
    _ ≤ 1 * q * (8 * Real.exp 20) * D := by gcongr
    _ = 8 * Real.exp 20 * q * D := by ring

/-- Growth of `F` inside the strip. -/
theorem phragmenLindelofAux_growth (h : HolomorphicNewform) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∃ K L : ℝ, ∀ u : ℂ, ((h.k : ℝ) - 1) / 2 - ε < u.re → u.re < ((h.k : ℝ) + 1) / 2 + ε →
      1 ≤ |u.im| → ‖phragmenLindelofAux h (((h.k : ℝ) + 1) / 2 + ε) u‖ ≤ K * Real.exp
          (L * |u.im|) := by
  set k : ℝ := (h.k : ℝ) with hk
  set b := (k + 1) / 2 + ε with hb
  have hk2 : (2 : ℝ) ≤ k := by simp only [hk]; exact_mod_cast h.two_le_k
  obtain ⟨C0, hC0, hCg⟩ := exists_norm_inv_Gamma_le_strip (k + 2)
  obtain ⟨L0, hL0⟩ := exists_norm_Λ_le_of_mem_strip h ((k - 1) / 2 - ε) b
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) (k / 2 + 2)) := by
    intro x hx
    refine (Real.differentiableAt_Gamma (fun m => ?_)).continuousAt.continuousWithinAt
    intro hm; have := hx.1; rw [hm] at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  obtain ⟨G, hG⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨(2 * Real.pi) ^ b * C0 * |L0| * |G| * C0, 2 * Real.pi, fun u h1 h2 _ => ?_⟩
  have hW : ‖classicalL h u‖ ≤ (2 * Real.pi) ^ b * (C0 * Real.exp (Real.pi * |u.im|)) * |L0| := by
    simp only [classicalL, norm_mul, norm_inv, norm_two_pi_cpow]
    have hp : (2 * Real.pi) ^ u.re ≤ (2 * Real.pi) ^ b :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) h2.le
    have hg := hCg u (by linarith) (by linarith)
    rw [norm_inv] at hg
    have hl := (hL0 u h1.le h2.le).trans (le_abs_self L0)
    gcongr
  have hg1 : ‖Complex.Gamma ((u + 2) / 2)‖ ≤ |G| := by
    refine (PhragmenLindelof.norm_Gamma_le_Gamma_re (by simp; linarith)).trans ?_
    have := hG ((u + 2) / 2).re ⟨by simp; linarith, by simp; linarith⟩
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_abs_self G)
  have hg2 : ‖(Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2))⁻¹‖ ≤
      C0 * Real.exp (Real.pi * |u.im|) := by
    refine (hCg _ (by simp; linarith) (by simp; linarith)).trans ?_
    have him : |((((2 * b + 2 : ℝ) : ℂ) - u) / 2).im| = |u.im| / 2 := by simp [abs_div]
    rw [him]
    gcongr
    have : 0 ≤ |u.im| := abs_nonneg _
    linarith
  have hexp : Real.exp (2 * Real.pi * |u.im|) =
      Real.exp (Real.pi * |u.im|) * Real.exp (Real.pi * |u.im|) := by
    rw [← Real.exp_add]; ring_nf
  unfold phragmenLindelofAux
  rw [norm_mul, norm_mul]
  calc ‖classicalL h u‖ * ‖Complex.Gamma ((u + 2) / 2)‖ *
        ‖(Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2))⁻¹‖
      ≤ ((2 * Real.pi) ^ b * (C0 * Real.exp (Real.pi * |u.im|)) * |L0|) * |G| *
          (C0 * Real.exp (Real.pi * |u.im|)) := by gcongr
    _ = _ := by rw [hexp]; ring

/-- **Phragmén–Lindelöf**: `F` is bounded on the closed strip `a ≤ Re u ≤ b`. -/
theorem exists_norm_phragmenLindelofAux_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {Δ : ℤ}
    {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, (((primitiveTwist g Δ).k : ℝ) - 1) / 2 - ε ≤ u.re →
      u.re ≤ (((primitiveTwist g Δ).k : ℝ) + 1) / 2 + ε →
      ‖phragmenLindelofAux (primitiveTwist g Δ) ((((primitiveTwist g Δ).k : ℝ) + 1) / 2 + ε) u‖ ≤
          C := by
  set h := primitiveTwist g Δ with hh
  have hk2 : (2 : ℝ) ≤ h.k := by exact_mod_cast h.two_le_k
  have hq1 : (1 : ℝ) ≤ ((level h : ℕ) : ℝ) := by
    have := h.one_le_q; simp only [level]; exact_mod_cast this
  obtain ⟨D, hD0, hD⟩ := classicalL_bounded_right hRP h hε0
  obtain ⟨K, L, hKL⟩ := phragmenLindelofAux_growth h hε0 hε
  have h8 : 1 ≤ 8 * Real.exp 20 := by
    have := Real.one_le_exp (show (0:ℝ) ≤ 20 by norm_num); linarith
  refine ⟨8 * Real.exp 20 * ((level h : ℕ) : ℝ) * D, by positivity, fun u h1 h2 => ?_⟩
  refine PhragmenLindelof.norm_le_of_vertical_strip (a' := -1) (by linarith) (by linarith)
    (by linarith [Real.pi_gt_three]) (phragmenLindelofAux_differentiableOn h _) hKL
    (fun z hz => phragmenLindelofAux_left g hε0 hε hD hz)
    (fun z hz => (phragmenLindelofAux_right h hε0 hD hz).trans ?_) h1 h2
  have : 1 ≤ 8 * Real.exp 20 * ((level h : ℕ) : ℝ) := by nlinarith
  nlinarith

/-- `‖W(u)‖ ≤ 2 e^{10} C ‖(u+2)/2‖^{b - Re u}` on the closed strip. -/
theorem classicalL_le_of_phragmenLindelofAux (h : HolomorphicNewform) {ε C : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 4)
    (hC : ∀ u : ℂ, ((h.k : ℝ) - 1) / 2 - ε ≤ u.re → u.re ≤ ((h.k : ℝ) + 1) / 2 + ε →
      ‖phragmenLindelofAux h (((h.k : ℝ) + 1) / 2 + ε) u‖ ≤ C) {u : ℂ}
    (h1 : ((h.k : ℝ) - 1) / 2 - ε ≤ u.re) (h2 : u.re ≤ ((h.k : ℝ) + 1) / 2 + ε) :
    ‖classicalL h u‖ ≤
      2 * Real.exp 10 * C * ‖(u + 2) / 2‖ ^ (((h.k : ℝ) + 1) / 2 + ε - u.re) := by
  set b := ((h.k : ℝ) + 1) / 2 + ε with hb
  have hk2 : (2 : ℝ) ≤ h.k := by exact_mod_cast h.two_le_k
  set θ : ℝ := b - u.re with hθ
  have hz : 1 ≤ (starRingEnd ℂ ((u + 2) / 2)).re := by
    rw [re_conj_div_two]; simp; linarith
  have I3 := Stirling.norm_Gamma_add_le hz 1 (θ := θ) (by rw [hθ]; linarith)
    (by rw [hθ]; push_cast; linarith)
  rw [← sub_div_two_eq_conj_add b u, PhragmenLindelof.norm_Gamma_conj, Complex.norm_conj] at I3
  have hf2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf2] at I3
  have hG0 : Complex.Gamma ((u + 2) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hW0 : Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hT : classicalL h u = phragmenLindelofAux h b u * Complex.Gamma
      ((((2 * b + 2 : ℝ) : ℂ) - u) / 2) *
      (Complex.Gamma ((u + 2) / 2))⁻¹ := by
    unfold phragmenLindelofAux
    rw [show ∀ A B C : ℂ, A * B * C⁻¹ * C * B⁻¹ = A * (B * B⁻¹) * (C⁻¹ * C) from
      fun A B C => by ring, mul_inv_cancel₀ hG0, inv_mul_cancel₀ hW0]
    ring
  have hfa := hC u h1 h2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hfa
  have hpos : 0 < ‖Complex.Gamma ((u + 2) / 2)‖ := norm_pos_iff.2 hG0
  rw [hT, norm_mul, norm_mul, norm_inv]
  have hq : ‖Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2)‖ *
      ‖Complex.Gamma ((u + 2) / 2)‖⁻¹ ≤ 2 * Real.exp 10 * ‖(u + 2) / 2‖ ^ θ := by
    rw [mul_inv_le_iff₀ hpos]; linarith
  calc ‖phragmenLindelofAux h b u‖ * ‖Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2)‖ *
        ‖Complex.Gamma ((u + 2) / 2)‖⁻¹
      = ‖phragmenLindelofAux h b u‖ * (‖Complex.Gamma ((((2 * b + 2 : ℝ) : ℂ) - u) / 2)‖ *
          ‖Complex.Gamma ((u + 2) / 2)‖⁻¹) := by ring
    _ ≤ C * (2 * Real.exp 10 * ‖(u + 2) / 2‖ ^ θ) := by gcongr
    _ = _ := by ring

/-- **The convexity bound for the primitive twists** (Iwaniec–Kowalski, Chapter 5): for
fundamental `Δ` and `η > 0`,
`|L(σ+it, g ⊗ χ_Δ)| ≪_η (1+|t|)^{(1-σ)+η}` for `0 ≤ σ ≤ 1`. -/
theorem RamanujanPetersson.exists_norm_twistL_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (Δ : ℤ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖twistL g Δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ ((1 - σ) + η) := by
  set h := primitiveTwist g Δ with hh
  set ε : ℝ := min η (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min hη (by norm_num)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hεη : ε ≤ η := min_le_left _ _
  obtain ⟨C, hC0, hCb⟩ := exists_norm_phragmenLindelofAux_le hRP g hε0 hε1
  rw [← hh] at hCb
  have hk2 : (2 : ℝ) ≤ h.k := by exact_mod_cast h.two_le_k
  set M : ℝ := (h.k : ℝ) + 3 with hM
  refine ⟨2 * Real.exp 10 * C * M ^ (2 : ℝ), fun σ t h0 h1 => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  set u : ℂ := s + ((h.k : ℂ) - 1) / 2 with hu
  have hure : u.re = σ + ((h.k : ℝ) - 1) / 2 := by simp [hu, hs]
  have huim : u.im = t := by simp [hu, hs]
  have hL : twistL g Δ s = classicalL h u := by
    rw [twistL, ← hh, unitaryL_eq_classicalL]
  rw [hL]
  have hb := classicalL_le_of_phragmenLindelofAux h hε0 hε1 hCb (u := u) (by rw [hure]; linarith)
    (by rw [hure]; linarith)
  set θ : ℝ := ((h.k : ℝ) + 1) / 2 + ε - u.re with hθ
  have hθ' : θ = 1 + ε - σ := by rw [hθ, hure]; ring
  have hθ0 : 0 ≤ θ := by rw [hθ']; linarith
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hn : ‖(u + 2) / 2‖ ≤ M * (1 + |t|) := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
    refine (Complex.norm_le_abs_re_add_abs_im (u + 2)).trans ?_
    have hre2 : (u + 2).re = σ + ((h.k : ℝ) - 1) / 2 + 2 := by simp [hure]
    have him2 : (u + 2).im = t := by simp [huim]
    rw [hre2, him2, abs_of_nonneg (by linarith : (0:ℝ) ≤ σ + ((h.k : ℝ) - 1) / 2 + 2), hM]
    nlinarith
  have hb1 : (1 : ℝ) ≤ 1 + |t| := by linarith
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; linarith
  have hp1 : ‖(u + 2) / 2‖ ^ θ ≤ (M * (1 + |t|)) ^ θ :=
    Real.rpow_le_rpow (norm_nonneg _) hn hθ0
  have hp2 : (M * (1 + |t|)) ^ θ = M ^ θ * (1 + |t|) ^ θ :=
    Real.mul_rpow (by linarith) (by linarith)
  have hp3 : M ^ θ ≤ M ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by rw [hθ']; linarith)
  have hp4 : (1 + |t|) ^ θ ≤ (1 + |t|) ^ ((1 - σ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by rw [hθ']; linarith)
  have hK : 0 ≤ 2 * Real.exp 10 * C := by positivity
  calc ‖classicalL h u‖ ≤ 2 * Real.exp 10 * C * ‖(u + 2) / 2‖ ^ θ := hb
    _ ≤ 2 * Real.exp 10 * C * (M ^ θ * (1 + |t|) ^ θ) := by rw [← hp2]; gcongr
    _ ≤ 2 * Real.exp 10 * C * (M ^ (2 : ℝ) * (1 + |t|) ^ ((1 - σ) + η)) := by gcongr
    _ = _ := by ring

end AnalyticRankExpDecay
