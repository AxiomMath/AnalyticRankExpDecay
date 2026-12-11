module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Data.FunLike.Fintype

import TauCeti.Analysis.Complex.PhragmenLindelof.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.LSeries.HurwitzZetaGrowth
import Mathlib.Tactic.Lemma

/-!
# Polynomial bounds for Dirichlet `L`-functions in vertical strips, uniform in the modulus

`‖(w - 1) L(w, χ)‖ ≤ B (m (2 + |w|))^A` for every Dirichlet character `χ` modulo `m` and
`|Re w| ≤ T`. This is what the continuation of the Eisenstein series needs: their Fourier
coefficients are `L(w, χ_ℓ)` up to finite Euler factors, with `χ_ℓ` of conductor `≤ 4N|ℓ|`.

The proof treats three regions (`M = max T 2 + 1`):

* `Re w ≥ 3/2`: the Dirichlet series, `‖L(w, χ)‖ ≤ ∑ n^{-3/2}`.
* `1 - M ≤ Re w ≤ -1/2`: `L(w, χ) = m^{-w} ∑_{a mod m} χ(a) ζ(w, a/m)` (Mathlib's definition of
  `ZMod.LFunction`), and each Hurwitz value is bounded uniformly in `a` by the Hurwitz functional
  equation (`hurwitzZeta_one_sub`): `ζ(1-u, a)` is `(2π)^{-u} Γ(u)` times exponential zeta values
  at `Re u ≥ 3/2`, and `‖Γ(u)‖ e^{π|Im u|/2} ≪ (2 + |Im u|)^M` by Stirling on vertical strips
  (TauCeti `exists_abs_log_norm_Gamma_vertical_sub_le`).
* `-1/2 ≤ Re w ≤ 3/2`: Phragmén–Lindelöf with polynomial edges for the entire extension of
  `(w - 1) L(w, χ)` (TauCeti `norm_le_mul_rpow_interp_of_isFiniteOrder`). Its finite order comes
  from `s (s-1) L(s, χ) = (polynomial combination of completedLFunction₀ and m^{-s}) / Γ_ℝ`, with
  TauCeti's `orderLE_completedLFunction₀` and `orderLE_inv_Gammaℝ`.

## Main results

* `exists_norm_sub_one_mul_LFunction_le`: for every `T` there are `A, B` with
  `‖(w - 1) L(w, χ)‖ ≤ B (m (2 + |w|))^A` for all characters `χ` modulo `m ≥ 1` and `|Re w| ≤ T`.

## References

* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53, American Mathematical Society, Providence, RI, 2004, Ch. 5 (convexity bounds).
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74, Springer,
  New York, 2000, Ch. 9–10.
-/

@[expose] public section

noncomputable section

namespace AnalyticRankExpDecay

open Complex HurwitzZeta

/-- Stirling upper bound in the form used below. -/
private lemma exists_norm_Gamma_mul_exp_le {M : ℝ} (hM : 3 / 2 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℂ, 3 / 2 ≤ u.re → u.re ≤ M →
      ‖Complex.Gamma u‖ * Real.exp (Real.pi * |u.im| / 2) ≤ K * (2 + |u.im|) ^ M := by
  obtain ⟨C, T₀, hS⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le (3 / 2) M
  set T₁ := max T₀ 1 with hT₁
  have hcont : ContinuousOn Real.Gamma (Set.Icc (3 / 2 : ℝ) M) := fun x hx =>
    (Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) < x := by linarith [hx.1]
      intro h; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨Real.exp (Real.log (2 * Real.pi) / 2 + |C|) + |G| * Real.exp (Real.pi * T₁ / 2) + 1,
    by positivity, fun u hu1 hu2 => ?_⟩
  set t := u.im
  set σ := u.re
  have hpos : 0 < u.re := by linarith
  have hbase : (1 : ℝ) ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hpowM : (1 : ℝ) ≤ (2 + |t|) ^ M := Real.one_le_rpow hbase (by linarith)
  have hE1 : 0 ≤ Real.exp (Real.log (2 * Real.pi) / 2 + |C|) := (Real.exp_pos _).le
  have hE2 : 0 ≤ |G| * Real.exp (Real.pi * T₁ / 2) := by positivity
  by_cases ht : T₁ ≤ |t|
  · have ht1 : 1 ≤ |t| := le_trans (le_max_right _ _) ht
    have ht0 : 0 < |t| := by linarith
    have hS' := hS u ⟨hu1, hu2⟩ (le_trans (le_max_left _ _) ht)
    have hΓpos : 0 < ‖Complex.Gamma u‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos hpos)
    have hlog : Real.log ‖Complex.Gamma u‖ ≤
        (σ - 1 / 2) * Real.log |t| - Real.pi * |t| / 2 + (Real.log (2 * Real.pi) / 2 + |C|) := by
      have h1 := (abs_le.1 hS').2
      have h2 : C / |t| ≤ |C| := by
        rw [div_le_iff₀ ht0]
        calc C ≤ |C| := le_abs_self C
          _ = |C| * 1 := (mul_one _).symm
          _ ≤ |C| * |t| := mul_le_mul_of_nonneg_left ht1 (abs_nonneg C)
      linarith
    have hΓ : ‖Complex.Gamma u‖ * Real.exp (Real.pi * |t| / 2) ≤
        |t| ^ (σ - 1 / 2) * Real.exp (Real.log (2 * Real.pi) / 2 + |C|) := by
      rw [← Real.exp_log hΓpos, ← Real.exp_add, Real.rpow_def_of_pos ht0, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    have hpow : |t| ^ (σ - 1 / 2) ≤ (2 + |t|) ^ M :=
      calc |t| ^ (σ - 1 / 2) ≤ (2 + |t|) ^ (σ - 1 / 2) :=
            Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by linarith)
        _ ≤ (2 + |t|) ^ M := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    calc ‖Complex.Gamma u‖ * Real.exp (Real.pi * |t| / 2)
        ≤ |t| ^ (σ - 1 / 2) * Real.exp (Real.log (2 * Real.pi) / 2 + |C|) := hΓ
      _ ≤ (2 + |t|) ^ M * Real.exp (Real.log (2 * Real.pi) / 2 + |C|) :=
          mul_le_mul_of_nonneg_right hpow hE1
      _ ≤ (Real.exp (Real.log (2 * Real.pi) / 2 + |C|) + |G| * Real.exp (Real.pi * T₁ / 2) + 1)
            * (2 + |t|) ^ M := by nlinarith
  · replace ht := not_le.1 ht
    have hΓ : ‖Complex.Gamma u‖ ≤ |G| := by
      refine (Complex.norm_Gamma_le_Gamma_re hpos).trans ?_
      have := hG σ ⟨hu1, hu2⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    have hexp : Real.exp (Real.pi * |t| / 2) ≤ Real.exp (Real.pi * T₁ / 2) := by
      apply Real.exp_le_exp.2
      have := Real.pi_pos
      nlinarith
    calc ‖Complex.Gamma u‖ * Real.exp (Real.pi * |t| / 2)
        ≤ |G| * Real.exp (Real.pi * T₁ / 2) :=
          mul_le_mul hΓ hexp (Real.exp_pos _).le (abs_nonneg G)
      _ ≤ (Real.exp (Real.log (2 * Real.pi) / 2 + |C|) + |G| * Real.exp (Real.pi * T₁ / 2) + 1)
            * (2 + |t|) ^ M := by nlinarith

/-- The sum `∑ 1 / n ^ (3/2)`, a bound for absolutely convergent series on `Re s ≥ 3/2`. -/
private def Z32 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)

private lemma hasSum_Z32 : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) Z32 :=
  (Real.summable_one_div_nat_rpow.2 (by norm_num)).hasSum

private lemma one_div_rpow_le_Z32_term {σ : ℝ} (hσ : 3 / 2 ≤ σ) (n : ℕ) :
    (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ σ) ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  split_ifs with hn
  · positivity
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hn1 hσ

private lemma norm_expZeta_le (a : UnitAddCircle) {u : ℂ} (hu : 3 / 2 ≤ u.re) :
    ‖expZeta a u‖ ≤ Z32 := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    have hs : 1 < u.re := by linarith
    rw [← (hasSum_expZeta_of_one_lt_re x hs).tsum_eq]
    refine tsum_of_norm_bounded hasSum_Z32 fun n => ?_
    refine le_trans ?_ (one_div_rpow_le_Z32_term hu n)
    split_ifs with hn
    · subst hn
      have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu; linarith
      simp [Complex.zero_cpow hu0]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      rw [norm_div, Complex.norm_natCast_cpow_of_pos hn0]
      have : ‖cexp (2 * Real.pi * I * x * n)‖ = 1 := by
        rw [show (2 * Real.pi * I * x * n : ℂ) = ((2 * Real.pi * x * n : ℝ) : ℂ) * I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [this]

private lemma norm_LFunction_le_Z32 {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hs : 3 / 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ Z32 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith), LSeries]
  refine tsum_of_norm_bounded hasSum_Z32 fun n => ?_
  refine le_trans ?_ (one_div_rpow_le_Z32_term hs n)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · gcongr
    exact DirichletCharacter.norm_le_one χ _

/-- Hurwitz zeta on `-(M-1) ≤ Re s ≤ -1/2`, uniformly in the parameter, via the functional
equation. -/
private lemma exists_norm_hurwitzZeta_left {M : ℝ} (hM : 3 / 2 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : UnitAddCircle) (s : ℂ), 1 - M ≤ s.re → s.re ≤ -1 / 2 →
      ‖hurwitzZeta a s‖ ≤ K * (2 + |s.im|) ^ M := by
  obtain ⟨K, hK, hΓ⟩ := exists_norm_Gamma_mul_exp_le hM
  have hZ : 0 ≤ Z32 := tsum_nonneg fun n => by positivity
  refine ⟨2 * (Z32 + 1) * K, by positivity, fun a s hs1 hs2 => ?_⟩
  set u := 1 - s with hu
  have hure : u.re = 1 - s.re := by simp [hu]
  have huim : u.im = -s.im := by simp [hu]
  have hu1 : 3 / 2 ≤ u.re := by linarith
  have hu2 : u.re ≤ M := by linarith
  have hsu : s = 1 - u := by simp [hu]
  have hnat : ∀ n : ℕ, u ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne1 : a ≠ 0 ∨ u ≠ 1 := Or.inr (by intro h; rw [h] at hu1; simp at hu1; linarith)
  rw [hsu, hurwitzZeta_one_sub a hnat hne1]
  have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-u)‖ ≤ 1 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
    simp; linarith
  have hE : ∀ c : ℝ, |c| = Real.pi →
      ‖cexp (c * I * u / 2)‖ ≤ Real.exp (Real.pi * |u.im| / 2) := by
    intro c hc
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (c * I * u / 2 : ℂ).re = -(c * u.im) / 2 := by
      simp [Complex.mul_re]
    rw [this]
    have h1 : -(c * u.im) ≤ |c * u.im| := neg_le_abs _
    rw [abs_mul, hc] at h1
    linarith
  have hE1 := hE (-Real.pi) (by rw [abs_neg, abs_of_pos Real.pi_pos])
  have hE2 := hE Real.pi (abs_of_pos Real.pi_pos)
  have hz1 := norm_expZeta_le a hu1
  have hz2 := norm_expZeta_le (-a) hu1
  have hG := hΓ u hu1 hu2
  rw [huim, abs_neg] at hG hE1 hE2
  set E := Real.exp (Real.pi * |s.im| / 2)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc ‖(2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma u *
        (cexp (-(Real.pi : ℂ) * I * u / 2) * expZeta a u +
          cexp ((Real.pi : ℂ) * I * u / 2) * expZeta (-a) u)‖
      ≤ 1 * ‖Complex.Gamma u‖ * (E * Z32 + E * Z32) := by
        rw [norm_mul, norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have hE1' : ‖cexp (-(Real.pi : ℂ) * I * u / 2)‖ ≤ E := by
          have := hE1; push_cast at this; exact this
        gcongr
    _ = 2 * Z32 * (‖Complex.Gamma u‖ * E) := by ring
    _ ≤ 2 * (Z32 + 1) * (K * (2 + |s.im|) ^ M) := by
        gcongr
        linarith
    _ = 2 * (Z32 + 1) * K * (2 + |(1 - u).im|) ^ M := by rw [← hsu]; ring

/-- `L(s, χ)` on `-(M-1) ≤ Re s ≤ -1/2`, polynomially in the modulus and the height. -/
private lemma exists_norm_LFunction_left {M : ℝ} (hM : 3 / 2 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
      1 - M ≤ s.re → s.re ≤ -1 / 2 →
      ‖DirichletCharacter.LFunction χ s‖ ≤ K * (m : ℝ) ^ M * (2 + |s.im|) ^ M := by
  obtain ⟨K, hK, hH⟩ := exists_norm_hurwitzZeta_left hM
  refine ⟨K, hK, fun m _ χ s hs1 hs2 => ?_⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  rw [DirichletCharacter.LFunction, ZMod.LFunction, norm_mul,
    Complex.norm_natCast_cpow_of_pos hm0]
  have hsum : ‖∑ j : ZMod m, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ ≤
      (m : ℝ) * (K * (2 + |s.im|) ^ M) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : ZMod m, ‖χ j * hurwitzZeta (ZMod.toAddCircle j) s‖
        ≤ ∑ _j : ZMod m, K * (2 + |s.im|) ^ M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖χ j‖ * ‖hurwitzZeta (ZMod.toAddCircle j) s‖
              ≤ 1 * (K * (2 + |s.im|) ^ M) := by
                gcongr
                · exact DirichletCharacter.norm_le_one χ j
                · exact hH _ s hs1 hs2
            _ = K * (2 + |s.im|) ^ M := one_mul _
      _ = (m : ℝ) * (K * (2 + |s.im|) ^ M) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hpow : (m : ℝ) ^ (-s).re ≤ (m : ℝ) ^ (M - 1) := by
    apply Real.rpow_le_rpow_of_exponent_le hm1
    simp; linarith
  calc (m : ℝ) ^ (-s).re * ‖∑ j : ZMod m, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖
      ≤ (m : ℝ) ^ (M - 1) * ((m : ℝ) * (K * (2 + |s.im|) ^ M)) := by
        gcongr
    _ = K * ((m : ℝ) ^ (M - 1) * m) * (2 + |s.im|) ^ M := by ring
    _ = K * (m : ℝ) ^ M * (2 + |s.im|) ^ M := by
        rw [Real.rpow_sub_one (by positivity : (m : ℝ) ≠ 0), div_mul_cancel₀ _ (by positivity)]

/-- `(s - 1) L(s, χ)` extends to an entire function. -/
private lemma exists_entire {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s, s ≠ 1 → F s = (s - 1) * DirichletCharacter.LFunction χ s := by
  by_cases h : χ = 1
  · subst h
    refine ⟨DirichletCharacter.LFunctionTrivChar₁ m,
      DirichletCharacter.differentiable_LFunctionTrivChar₁ m, fun s hs => ?_⟩
    simp [Function.update_of_ne hs]
  · exact ⟨fun s => (s - 1) * DirichletCharacter.LFunction χ s,
      (differentiable_id.sub_const 1).mul (DirichletCharacter.differentiable_LFunction h),
      fun s _ => rfl⟩

private lemma orderLE_id : TauCeti.OrderLE (fun s : ℂ => s) 1 := by
  have := (Polynomial.X : Polynomial ℂ).orderLE_eval.mono (zero_le_one' ℝ)
  simpa using this

private lemma orderLE_natCast_cpow_neg (m : ℕ) [NeZero m] :
    TauCeti.OrderLE (fun s : ℂ => (m : ℂ) ^ (-s)) 1 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h : (fun s : ℂ => (m : ℂ) ^ (-s)) = fun s => cexp (-Complex.log m * s) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero hm]
    ring_nf
  rw [h]
  exact TauCeti.orderLE_cexp_mul _

/-- The entire extension of `(s - 1) L(s, χ)` has finite order, given the completed
representation `L = Λ · G` with `G` of order one. -/
private lemma isFiniteOrder_aux {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {F G : ℂ → ℂ}
    (hF : ∀ s, s ≠ 1 → F s = (s - 1) * DirichletCharacter.LFunction χ s)
    (hG : TauCeti.OrderLE G 1)
    (hL : ∀ s, s ≠ 0 →
      DirichletCharacter.LFunction χ s = ZMod.completedLFunction (⇑χ) s * G s) :
    TauCeti.IsFiniteOrder F := by
  set c₀ : ℂ := χ 0
  set c₁ : ℂ := ∑ j, χ j
  let E : ℂ → ℂ := fun s => (s * (s - 1) * ZMod.completedLFunction₀ (⇑χ) s
      - (s - 1) * ((m : ℂ) ^ (-s) * c₀) + s * ((m : ℂ) ^ (-s) * c₁)) * G s
  have hE : TauCeti.OrderLE E 1 := by
    have h1 := orderLE_id
    have hc := fun c : ℂ => TauCeti.orderLE_const c 1
    have hsub : TauCeti.OrderLE (fun s : ℂ => s - 1) 1 := h1.sub (hc 1)
    have hp := orderLE_natCast_cpow_neg m
    have hΛ := ZMod.orderLE_completedLFunction₀ (⇑χ)
    exact ((((h1.mul hsub).mul hΛ).sub (hsub.mul (hp.mul (hc c₀)))).add
      (h1.mul (hp.mul (hc c₁)))).mul hG
  have heq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → s * F s = E s := by
    intro s h0 h1
    have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [hF s h1, hL s h0, ZMod.completedLFunction_eq]
    simp only [E]
    field_simp
    ring
  refine hE.isFiniteOrder.of_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 : ℝ)] with s hs
  have h0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; linarith
  have h1 : s ≠ 1 := by intro h; rw [h, norm_one] at hs; linarith
  rw [one_mul, ← heq s h0 h1, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

private lemma isFiniteOrder_of_eq {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {F : ℂ → ℂ}
    (hF : ∀ s, s ≠ 1 → F s = (s - 1) * DirichletCharacter.LFunction χ s) :
    TauCeti.IsFiniteOrder F := by
  rcases χ.even_or_odd with hχ | hχ
  · refine isFiniteOrder_aux χ hF TauCeti.orderLE_inv_Gammaℝ fun s hs => ?_
    rw [DirichletCharacter.LFunction, ZMod.LFunction_eq_completed_div_gammaFactor_even
      hχ.to_fun s (Or.inl hs), div_eq_mul_inv]
  · have hG : TauCeti.OrderLE (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) 1 := by
      have := TauCeti.orderLE_inv_Gammaℝ.comp_mul_add 1 1
      simpa using this
    refine isFiniteOrder_aux χ hF hG fun s _ => ?_
    rw [DirichletCharacter.LFunction, ZMod.LFunction_eq_completed_div_gammaFactor_odd
      hχ.to_fun s, div_eq_mul_inv]

theorem exists_norm_sub_one_mul_LFunction_le (T : ℝ) :
    ∃ A B : ℝ, 0 < B ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (w : ℂ), |w.re| ≤ T →
      ‖(w - 1) * DirichletCharacter.LFunction χ w‖ ≤ B * ((m : ℝ) * (2 + ‖w‖)) ^ A := by
  set M : ℝ := max T 2 + 1 with hMdef
  have hM3 : 3 ≤ M := by have := le_max_right T 2; linarith
  have hMT : T + 1 ≤ M := by have := le_max_left T 2; linarith
  obtain ⟨KL, hKL, hLeft⟩ := exists_norm_LFunction_left (M := M) (by linarith)
  have hZ : 0 ≤ Z32 := tsum_nonneg fun n => by positivity
  set B : ℝ := (3 : ℝ) ^ (2 * (M + 1)) * (M * (KL + Z32 + 1)) with hB
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (M + 1)) := Real.one_le_rpow (by norm_num) (by linarith)
  have hBpos : 0 < B := by positivity
  refine ⟨M + 1, B, hBpos, fun m _ χ w hw => ?_⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmM : (1 : ℝ) ≤ (m : ℝ) ^ M := Real.one_le_rpow hm1 (by linarith)
  -- the core bound, in terms of the height
  suffices hcore : ∀ s : ℂ, s ≠ 1 → |s.re| ≤ T →
      ‖(s - 1) * DirichletCharacter.LFunction χ s‖ ≤ B * ((m : ℝ) ^ M * (2 + |s.im|) ^ (M + 1)) by
    have hfin : B * ((m : ℝ) ^ M * (2 + |w.im|) ^ (M + 1)) ≤
        B * ((m : ℝ) * (2 + ‖w‖)) ^ (M + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have e1 : (m : ℝ) ^ M ≤ (m : ℝ) ^ (M + 1) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      have e2 : (2 + |w.im|) ^ (M + 1) ≤ (2 + ‖w‖) ^ (M + 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith [Complex.abs_im_le_norm w])
          (by linarith)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul e1 e2 (by positivity) (by positivity)) hBpos.le
    by_cases hw1 : w = 1
    · subst hw1
      simp only [sub_self, zero_mul, norm_zero]
      positivity
    · exact (hcore w hw1 hw).trans hfin
  obtain ⟨F, hFd, hF⟩ := exists_entire χ
  have hFo := isFiniteOrder_of_eq χ hF
  set C : ℝ := M * (KL + Z32 + 1) * (m : ℝ) ^ M with hC
  have hCpos : 0 < C := by positivity
  have hbase : ∀ t : ℝ, (1 : ℝ) ≤ 2 + |t| := fun t => by linarith [abs_nonneg t]
  -- `‖s - 1‖ ≤ M (2 + |t|)` on the strip
  have hs1 : ∀ s : ℂ, |s.re| ≤ M - 1 → ‖s - 1‖ ≤ M * (2 + |s.im|) := by
    intro s hs
    have h := norm_le_abs_re_add_abs_im (s - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have : |s.re - 1| ≤ M := by
      have := abs_sub s.re 1; simp at this; linarith
    nlinarith [abs_nonneg s.im]
  have hpow1 : ∀ t : ℝ, (2 + |t|) ^ M * (2 + |t|) = (2 + |t|) ^ (M + 1) := fun t =>
    (Real.rpow_add_one (by linarith [hbase t]) M).symm
  -- left region
  have hLeftF : ∀ s : ℂ, s ≠ 1 → 1 - M ≤ s.re → s.re ≤ -1 / 2 →
      ‖F s‖ ≤ C * (2 + |s.im|) ^ (M + 1) := by
    intro s hs hs1' hs2
    rw [hF s hs, norm_mul]
    have hsn := hs1 s (by rw [abs_le]; constructor <;> linarith)
    have hL := hLeft m χ s hs1' hs2
    calc ‖s - 1‖ * ‖DirichletCharacter.LFunction χ s‖
        ≤ (M * (2 + |s.im|)) * (KL * (m : ℝ) ^ M * (2 + |s.im|) ^ M) := by gcongr
      _ = M * KL * (m : ℝ) ^ M * ((2 + |s.im|) ^ M * (2 + |s.im|)) := by ring
      _ ≤ C * (2 + |s.im|) ^ (M + 1) := by
        rw [hpow1, hC]
        gcongr
        nlinarith
  -- right region
  have hRightF : ∀ s : ℂ, s ≠ 1 → 3 / 2 ≤ s.re → s.re ≤ M - 1 →
      ‖F s‖ ≤ C * (2 + |s.im|) ^ (M + 1) := by
    intro s hs hs1' hs2
    rw [hF s hs, norm_mul]
    have hsn := hs1 s (by rw [abs_le]; constructor <;> linarith)
    have hL := norm_LFunction_le_Z32 χ hs1'
    have hp : (2 + |s.im|) ≤ (2 + |s.im|) ^ (M + 1) := by
      conv_lhs => rw [← Real.rpow_one (2 + |s.im|)]
      exact Real.rpow_le_rpow_of_exponent_le (hbase _) (by linarith)
    calc ‖s - 1‖ * ‖DirichletCharacter.LFunction χ s‖
        ≤ (M * (2 + |s.im|)) * Z32 := by gcongr
      _ ≤ (M * (KL + Z32 + 1) * (m : ℝ) ^ M) * (2 + |s.im|) ^ (M + 1) := by
        have : M * (2 + |s.im|) * Z32 ≤ M * (KL + Z32 + 1) * 1 * (2 + |s.im|) := by
          have h0 : 0 ≤ M * (2 + |s.im|) := by positivity
          calc M * (2 + |s.im|) * Z32 ≤ M * (2 + |s.im|) * (KL + Z32 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) h0
            _ = M * (KL + Z32 + 1) * 1 * (2 + |s.im|) := by ring
        calc M * (2 + |s.im|) * Z32 ≤ M * (KL + Z32 + 1) * 1 * (2 + |s.im|) := this
          _ ≤ M * (KL + Z32 + 1) * (m : ℝ) ^ M * (2 + |s.im|) ^ (M + 1) := by
            gcongr
  -- boundary lines of the middle strip
  have hFne : ∀ s : ℂ, s.re = -1 / 2 ∨ s.re = 3 / 2 → s ≠ 1 := by
    rintro s (h | h) rfl <;> norm_num at h
  have ha : ∀ s : ℂ, s.re = -1 / 2 → ‖F s‖ ≤ C * (2 + |s.im|) ^ (M + 1) := fun s h =>
    hLeftF s (hFne s (Or.inl h)) (by linarith) h.le
  have hb : ∀ s : ℂ, s.re = 3 / 2 → ‖F s‖ ≤ C * (2 + |s.im|) ^ (M + 1) := fun s h =>
    hRightF s (hFne s (Or.inr h)) h.ge (by linarith)
  intro s hs hsT
  rw [← hF s hs]
  have hsT' := abs_le.1 hsT
  have hBC : C * (2 + |s.im|) ^ (M + 1) ≤ B * ((m : ℝ) ^ M * (2 + |s.im|) ^ (M + 1)) := by
    rw [hB, hC]
    have : 0 ≤ M * (KL + Z32 + 1) * (m : ℝ) ^ M * (2 + |s.im|) ^ (M + 1) := by positivity
    nlinarith
  rcases lt_or_ge s.re (-1 / 2) with h1 | h1
  · exact (hLeftF s hs (by linarith) h1.le).trans hBC
  rcases le_or_gt s.re (3 / 2) with h2 | h2
  · have hPL := TauCeti.PhragmenLindelof.norm_le_mul_rpow_interp_of_isFiniteOrder
      (a := -1 / 2) (b := 3 / 2) (d := 2) (p := M + 1) (q := M + 1) (z := s)
      (by norm_num) hFd.diffContOnCl hFo ha hb ⟨h1, h2⟩
    set θ := (s.re - -1 / 2) / (3 / 2 - -1 / 2)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by norm_num)
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    have hexp : (1 - θ) * (M + 1) + θ * (M + 1) = M + 1 := by ring
    have hCC : C ^ (1 - θ) * C ^ θ = C := by
      rw [← Real.rpow_add hCpos]; simp
    have hmax : max |M + 1| |M + 1| = M + 1 := by
      rw [max_self, abs_of_pos (by linarith)]
    have h32 : ((3 / 2 - -1 / 2) / 2 + 2 : ℝ) = 3 := by norm_num
    rw [hexp, hmax, h32] at hPL
    refine hPL.trans (le_of_eq ?_)
    calc (3 : ℝ) ^ (2 * (M + 1)) * C ^ (1 - θ) * C ^ θ * (2 + |s.im|) ^ (M + 1)
        = (3 : ℝ) ^ (2 * (M + 1)) * (C ^ (1 - θ) * C ^ θ) * (2 + |s.im|) ^ (M + 1) := by ring
      _ = _ := by rw [hCC, hB, hC]; ring
  · exact (hRightF s hs h2.le (by linarith)).trans hBC


end AnalyticRankExpDecay

end

end
