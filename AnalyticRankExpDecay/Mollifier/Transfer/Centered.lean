module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.Mollifier.Bilinear.Identity
import AnalyticRankExpDecay.Mollifier.Expectations
import AnalyticRankExpDecay.Mollifier.FullModelFactorization
import AnalyticRankExpDecay.Mollifier.Transfer.Uncentered
import AnalyticRankExpDecay.Mollifier.TwistGrowth
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The centered finite-mollifier transfer

The centered version of `transfer_uncentered`: for admissible data and a smooth weight `Φ`
supported in `I`,
`∑_{r odd} Φ(r/D) |K_r T_r(H) - 1|² = (D/2) ∫ Φ(t) 𝔼_int |K(ξ) T(t, ξ; H) - 1|² dt`
up to `O(𝓔 max(1, 𝓜(H))²)`. Expanding `|z - 1|² = |z|² - 2 Re z + 1`, the square term is the
homogeneous transfer and the cross term is the bilinear identity applied to the pair
`(k, H)` and the auxiliary pair `(δ₁, H_*)` with `H_*(t, x) = ψ(t) β(x)`, for which
`K_r T_r(H_*) = 1` for every odd `r` in the support of `Φ(·/D)` and the model side is `1`.

## Main results

* `transfer_centered`: the centered finite-mollifier transfer.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace Mollifier

open MeasureTheory

/-! ### The auxiliary pair `(k₁, H_*)` -/

/-- The `x`-profile `β(x) = ζ(4x - 2) ζ(6 - 4x)`: `β(1) = 1`, `β = 0` off `(1/2, 3/2)`. -/
private noncomputable def bumpX (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x - 2) * Real.smoothTransition (6 - 4 * x)

/-- The `t`-profile `ψ(t) = ζ(2t/a - 1) ζ(b + 1 - t)`: `ψ = 1` on `[a, b]`, `ψ = 0` off
`[a/2, b+1]`. -/
private noncomputable def bumpT (a b t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / a - 1) * Real.smoothTransition (b + 1 - t)

/-- `H_*(t, x) = ψ(t) β(x)`. -/
private noncomputable def centeringWeight (a b : ℝ) : ℝ → ℝ → ℂ :=
  fun t x => (bumpT a b t : ℂ) * (bumpX x : ℂ)

/-- The constant mollifier `k₁ = δ₁`. -/
private noncomputable def centeringMollifier : ℕ →₀ ℂ := Finsupp.single 1 1

private lemma bumpX_one : bumpX 1 = 1 := by
  unfold bumpX
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

private lemma bumpX_eq_zero {x : ℝ} (hx : x ≤ 1 / 2 ∨ 3 / 2 ≤ x) : bumpX x = 0 := by
  unfold bumpX
  rcases hx with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 6 - 4 * x) (by linarith), mul_zero]

private lemma bumpT_eq_one {a b t : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ b) : bumpT a b t
    = 1 := by
  unfold bumpT
  have : 1 ≤ 2 * t / a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  rw [Real.smoothTransition.one_of_one_le this,
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma bumpT_eq_zero {a b t : ℝ} (ha : 0 < a) (h : t ∉ Set.Icc (a / 2) (b + 1)) :
    bumpT a b t = 0 := by
  unfold bumpT
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · have : 2 * t / a - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one ha]; linarith
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := b + 1 - t) (by linarith), mul_zero]

private lemma bumpX_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpX := by
  unfold bumpX
  exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma bumpT_contDiff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpT a b) := by
  unfold bumpT
  exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const a).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma transferMollifier_centeringMollifier (r : ℤ) : transferMollifier centeringMollifier r
    = 1 := by
  unfold transferMollifier finitePolynomialEval centeringMollifier
  simp [quadraticCharacter_one]

private lemma eval_centeringMollifier (xi : ℕ → ℂ) : finitePolynomialEval centeringMollifier
    (multiplicativeState xi) = 1 := by
  unfold finitePolynomialEval centeringMollifier
  simp [multiplicativeState_one]

private lemma centeringWeight_nat (a b t : ℝ) {n : ℕ} (hn : n ≠ 1) : centeringWeight a b t (n : ℝ)
    = 0 := by
  unfold centeringWeight
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · have : n = 0 := by omega
    subst this
    rw [bumpX_eq_zero (Or.inl (by norm_num))]; simp
  · have : (2 : ℝ) ≤ n := by exact_mod_cast h
    rw [bumpX_eq_zero (Or.inr (by linarith))]; simp

private lemma transferNumerator_centeringWeight (g : HolomorphicNewform) (D N a b : ℝ) (hN : 1 ≤ N)
    (r : ℤ) :
    transferNumerator g D N (centeringWeight a b) r = bumpT a b ((r : ℝ) / D) := by
  unfold transferNumerator
  have h1 : 1 ∈ Finset.Icc 1 ⌊2 * N⌋₊ := by
    simp only [Finset.mem_Icc, le_refl, true_and]
    exact Nat.le_floor (by push_cast; linarith)
  rw [Finset.sum_eq_single_of_mem 1 h1]
  · simp [normalizedHeckeCoeff_one, quadraticCharacter_one, centeringWeight, bumpX_one]
  · intro n _ hn
    rw [centeringWeight_nat a b _ hn]; simp

private lemma modelNumerator_centeringWeight (g : HolomorphicNewform) (N t a b : ℝ) (hN : 1 ≤ N)
    (xi : ℕ → ℂ) : modelNumerator g N t (centeringWeight a b) xi = bumpT a b t := by
  unfold modelNumerator
  have h1 : 1 ∈ Finset.Icc 1 ⌊2 * N⌋₊ := by
    simp only [Finset.mem_Icc, le_refl, true_and]
    exact Nat.le_floor (by push_cast; linarith)
  rw [Finset.sum_eq_single_of_mem 1 h1]
  · simp [normalizedHeckeCoeff_one, multiplicativeState_one, centeringWeight, bumpX_one]
  · intro n _ hn
    rw [centeringWeight_nat a b _ hn]; simp

/-! ### Admissibility of the lifted and auxiliary data -/

private lemma log_bounds_of_exp_le {D : ℝ} (hD : Real.exp 16 ≤ D) :
    16 ≤ Real.log D ∧ 1 ≤ Real.log (2 + Real.log D) := by
  have h16 : 16 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos 16) hD
    rwa [Real.log_exp] at this
  refine ⟨h16, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private lemma transferAdmissible_mono {g : HolomorphicNewform} {C C' : ℝ} {I I' : Set ℝ}
    {D U N eps : ℝ} {k : ℕ →₀ ℂ} {H : ℝ → ℝ → ℂ}
    (h : TransferAdmissible g C I D U N eps k H) (hCC : C ≤ C') (hII : I ⊆ I')
    (hI'c : IsCompact I') (hI'p : I' ⊆ Set.Ioi 0) :
    TransferAdmissible g C' I' D U N eps k H := by
  obtain ⟨_, _, hC, hD, hU1, hN1, hUD, hND, hUN, he, he', he'', hk, hkb, hHs, hHv, hHb⟩ := h
  obtain ⟨h16, hl⟩ := log_bounds_of_exp_le hD
  refine ⟨hI'c, hI'p, lt_of_lt_of_le hC hCC, hD, hU1, hN1, hUD, hND, hUN, he, he', he'', hk,
    ?_, hHs, ?_, hHb⟩
  · intro u
    have hX : 0 ≤ Real.log D * Real.log (2 + Real.log D) * (divisorFunction 6 u : ℝ) *
        (u : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc ‖k u‖ ≤ _ := hkb u
      _ = C * (Real.log D * Real.log (2 + Real.log D) * (divisorFunction 6 u : ℝ) *
          (u : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C' * (Real.log D * Real.log (2 + Real.log D) * (divisorFunction 6 u : ℝ) *
          (u : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_right hCC hX
      _ = _ := by ring
  · intro t x hx
    apply hHv
    rintro ⟨ht, hx'⟩
    exact hx ⟨hII ht, hx'⟩

private lemma one_le_divisorFunction_six_one : 1 ≤ divisorFunction 6 1 := by
  unfold divisorFunction
  simp only [one_ne_zero, ite_false]
  apply Finset.card_pos.mpr
  exact ⟨fun _ => 1, by simp⟩

private lemma bumpX_hasCompactSupport : HasCompactSupport bumpX := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  exact bumpX_eq_zero (hx.imp le_of_lt le_of_lt)

private lemma bumpT_hasCompactSupport {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasCompactSupport (bumpT a b) :=
  HasCompactSupport.intro (isCompact_Icc (a := a / 2) (b := b + 1))
    (fun _ ht => bumpT_eq_zero ha ht)

private lemma centeringWeight_contDiff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞)
    (Function.uncurry (centeringWeight a b)) := by
  have : Function.uncurry (centeringWeight a b) =
      fun p : ℝ × ℝ => ((bumpT a b p.1 : ℝ) : ℂ) * ((bumpX p.2 : ℝ) : ℂ) := rfl
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp ((bumpT_contDiff a b).comp contDiff_fst)).mul
    (Complex.ofRealCLM.contDiff.comp (bumpX_contDiff.comp contDiff_snd))

private lemma exists_uniform_bound_of_forall {F : ℕ → ℝ → ℂ} (hF : ∀ n, ∃ C, ∀ x, ‖F n x‖ ≤ C) :
    ∀ M : ℕ, ∃ C, ∀ n ≤ M, ∀ x, ‖F n x‖ ≤ C := by
  intro M
  induction M with
  | zero =>
    obtain ⟨C, hC⟩ := hF 0
    exact ⟨C, fun n hn x => by rw [Nat.le_zero.mp hn]; exact hC x⟩
  | succ M ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hF (M + 1)
    refine ⟨max C C', fun n hn x => ?_⟩
    rcases Nat.lt_or_ge n (M + 1) with h | h
    · exact (hC n (by omega) x).trans (le_max_left _ _)
    · rw [show n = M + 1 by omega]; exact (hC' x).trans (le_max_right _ _)

private lemma logDeriv_iterate_const_mul (m : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    logarithmicDerivative^[m] (fun y => c * f y) =
      fun x => c * (logarithmicDerivative^[m] f) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    unfold logarithmicDerivative
    rw [deriv_const_mul_field']
    ring

private lemma contDiff_logDeriv_iterate (m : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (logarithmicDerivative^[m] f) ∧
      HasCompactSupport (logarithmicDerivative^[m] f) := by
  induction m with
  | zero => exact ⟨hf, hfc⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · exact Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp h1).2
    · exact h2.deriv.mul_left (f := fun x : ℝ => (x : ℂ))

private lemma iteratedDeriv_ofReal_mul_const (h : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (c : ℂ) :
    iteratedDeriv h (fun s => (f s : ℂ) * c) = fun s => ((iteratedDeriv h f s : ℝ) : ℂ) * c := by
  induction h generalizing f with
  | zero => simp
  | succ h ih =>
    have hd : deriv (fun s => (f s : ℂ) * c) = fun s => ((deriv f s : ℝ) : ℂ) * c := by
      funext s
      have hfd : DifferentiableAt ℝ f s := (hf.differentiable (by simp)) s
      exact ((hfd.hasDerivAt.ofReal_comp).mul_const c).deriv
    rw [iteratedDeriv_succ', hd, ih (contDiff_infty_iff_deriv.mp hf).2, iteratedDeriv_succ']

private lemma iteratedDeriv_hasCompactSupport (h : ℕ) {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (iteratedDeriv h f) := by
  rw [iteratedDeriv_eq_iterate]
  induction h with
  | zero => exact hf
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.deriv

private lemma centeringWeight_bddAbove {a : ℝ} (ha : 0 < a) (b : ℝ) :
    BddAbove (transferSeminormValues (centeringWeight a b)) := by
  have hβ : ∀ m, ∃ C, ∀ x,
      ‖(logarithmicDerivative^[m] (fun y : ℝ => ((bumpX y : ℝ) : ℂ))) x‖ ≤ C := by
    intro m
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ((bumpX y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp bumpX_contDiff
    have hfc : HasCompactSupport (fun y : ℝ => ((bumpX y : ℝ) : ℂ)) :=
      bumpX_hasCompactSupport.comp_left Complex.ofReal_zero
    obtain ⟨h1, h2⟩ := contDiff_logDeriv_iterate m hf hfc
    exact h1.continuous.bounded_above_of_compact_support h2
  have hψ : ∀ h, ∃ C, ∀ t, ‖((iteratedDeriv h (bumpT a b) t : ℝ) : ℂ)‖ ≤ C := by
    intro h
    have h1 : Continuous (fun t => ((iteratedDeriv h (bumpT a b) t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((bumpT_contDiff a b).continuous_iteratedDeriv h (by simp))
    have h2 : HasCompactSupport (fun t => ((iteratedDeriv h (bumpT a b) t : ℝ) : ℂ)) :=
      (iteratedDeriv_hasCompactSupport h (bumpT_hasCompactSupport ha b)).comp_left
        Complex.ofReal_zero
    exact h1.bounded_above_of_compact_support h2
  obtain ⟨Cβ, hCβ⟩ := exists_uniform_bound_of_forall hβ 12
  obtain ⟨Cψ, hCψ⟩ := exists_uniform_bound_of_forall hψ 32
  refine ⟨Cψ * Cβ, ?_⟩
  rintro _ ⟨h, hh, m, hm, t, x, rfl⟩
  have hfun : (fun s : ℝ => (logarithmicDerivative^[m] (fun y : ℝ => centeringWeight a b s y)) x) =
      fun s => ((bumpT a b s : ℝ) : ℂ) *
        (logarithmicDerivative^[m] (fun y : ℝ => ((bumpX y : ℝ) : ℂ))) x := by
    funext s
    unfold centeringWeight
    rw [logDeriv_iterate_const_mul]
  rw [hfun, iteratedDeriv_ofReal_mul_const h (bumpT_contDiff a b), norm_mul]
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0 (by omega) t)
  exact mul_le_mul (hCψ h hh t) (hCβ m hm x) (norm_nonneg _) hCψ0

private lemma admissible_centeringWeight {g : HolomorphicNewform} {C : ℝ} {I : Set ℝ}
    {D U N eps : ℝ}
    {k : ℕ →₀ ℂ} {H : ℝ → ℝ → ℂ} (h : TransferAdmissible g C I D U N eps k H)
    {C' a b : ℝ} (hC' : 1 ≤ C') (ha : 0 < a) :
    TransferAdmissible g C' (Set.Icc (a / 2) (b + 1)) D U N eps centeringMollifier
        (centeringWeight a b) := by
  obtain ⟨_, _, _, hD, hU1, hN1, hUD, hND, hUN, he, he', he'', _, _, _, _, _⟩ := h
  obtain ⟨h16, hl⟩ := log_bounds_of_exp_le hD
  refine ⟨isCompact_Icc, fun t ht => lt_of_lt_of_le (half_pos ha) ht.1, by linarith, hD, hU1, hN1,
    hUD, hND, hUN, he, he', he'', ?_, ?_, centeringWeight_contDiff a b, ?_,
        centeringWeight_bddAbove ha b⟩
  · intro u hu
    have : u = 1 := by
      have := Finsupp.support_single_subset hu
      simpa using this
    subst this
    exact ⟨one_pos, by simpa using hU1, Nat.coprime_one_left _⟩
  · intro u
    by_cases hu : u = 1
    · subst hu
      have hd : (1 : ℝ) ≤ (divisorFunction 6 1 : ℝ) := by
        exact_mod_cast one_le_divisorFunction_six_one
      simp only [centeringMollifier, Finsupp.single_eq_same, norm_one, Nat.cast_one, Real.one_rpow,
          mul_one]
      have h1 : 1 ≤ C' * Real.log D := by nlinarith
      have h2 : 1 ≤ C' * Real.log D * Real.log (2 + Real.log D) := by nlinarith
      nlinarith
    · simp only [centeringMollifier, Finsupp.single_apply, Ne.symm hu, ite_false, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro t x hx
    unfold centeringWeight
    by_cases ht : t ∈ Set.Icc (a / 2) (b + 1)
    · have hx' : x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) := fun hx' => hx ⟨ht, hx'⟩
      simp only [Set.mem_Icc, not_and_or, not_le] at hx'
      rw [bumpX_eq_zero (hx'.imp le_of_lt (fun h => by linarith))]
      simp
    · rw [bumpT_eq_zero ha ht]; simp

/-! ### Finite prime expectations -/

private lemma integerPrimeExpectation_const (S P : Finset ℕ) (η : ℕ → ℂ) (c : ℂ) :
    integerPrimeExpectation S P η (fun _ => c) = c := by
  unfold integerPrimeExpectation finitePrimeExpectation
  rw [← Finset.mul_sum]
  have hw : ∀ p : ℕ, (∑ j : Fin 3, ((primeStateLaw (fun p => 1 / (p : ℝ)) p j : ℝ) : ℂ)) = 1 := by
    intro p
    rw [← Complex.ofReal_sum, Fin.sum_univ_three]
    simp only [primeStateLaw]
    norm_num
    ring_nf
  have h2 : ∏ p : ↥(P \ S), ∑ j : Fin 3,
      ((primeStateLaw (fun p => 1 / (p : ℝ)) p j : ℝ) : ℂ) = 1 :=
    Finset.prod_eq_one fun p _ => hw p
  rw [Fintype.prod_sum] at h2
  rw [h2, mul_one]

private lemma integerPrimeExpectation_normSq_sub_one (S P : Finset ℕ) (η : ℕ → ℂ)
    (A : (ℕ → ℂ) → ℂ) :
    integerPrimeExpectation S P η (fun ξ => ((‖A ξ - 1‖ ^ 2 : ℝ) : ℂ)) =
      integerPrimeExpectation S P η (fun ξ => ((‖A ξ‖ ^ 2 : ℝ) : ℂ)) -
        integerPrimeExpectation S P η A -
        integerPrimeExpectation S P η (fun ξ => (starRingEnd ℂ) (A ξ)) + 1 := by
  have h1 := integerPrimeExpectation_const S P η 1
  have key : ∀ z : ℂ,
      ((‖z - 1‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) - z - (starRingEnd ℂ) z + 1 := by
    intro z
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', map_sub, map_one]
    ring
  conv_rhs => rw [← h1]
  unfold integerPrimeExpectation finitePrimeExpectation
  simp only [key, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma integerPrimeExpectation_eq_of_subset {P' P : Finset ℕ} (A : (ℕ → ℂ) → ℂ)
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P', ξ p = ξ' p) → A ξ = A ξ') (hP : P' ⊆ P) :
    integerPrimeExpectation ∅ P' (fun _ => 0) A = integerPrimeExpectation ∅ P 0 A := by
  unfold integerPrimeExpectation
  exact (finitePrimeExpectation_eq_of_subset _ ∅ P' P (fun _ => 0) A
    (fun ξ ξ' h => hA ξ ξ' (fun p hp => h p (by simp [hp]))) hP).symm

private lemma continuous_integerPrimeExpectation (S P : Finset ℕ) (η : ℕ → ℂ) (G : ℝ → (ℕ → ℂ) → ℂ)
    (hG : ∀ ξ, Continuous fun t => G t ξ) :
    Continuous fun t => integerPrimeExpectation S P η (G t) := by
  unfold integerPrimeExpectation finitePrimeExpectation
  exact continuous_finsetSum _ fun s _ => (hG _).mul continuous_const

private lemma continuous_mollifiedModel (g : HolomorphicNewform) (N : ℝ) (k : ℕ →₀ ℂ)
    (H : ℝ → ℝ → ℂ)
    (hH : ∀ x, Continuous fun t => H t x) (ξ : ℕ → ℂ) :
    Continuous fun t =>
      finitePolynomialEval k (multiplicativeState ξ) * modelNumerator g N t H ξ := by
  refine continuous_const.mul ?_
  unfold modelNumerator
  refine continuous_finsetSum _ fun n _ => ?_
  split_ifs
  · exact continuous_const.mul (hH _)
  · exact continuous_const

private lemma continuous_centeringWeight_slice {g : HolomorphicNewform} {C : ℝ} {I : Set ℝ}
    {D U N eps : ℝ}
    {k : ℕ →₀ ℂ} {H : ℝ → ℝ → ℂ} (h : TransferAdmissible g C I D U N eps k H) (x : ℝ) :
    Continuous fun t => H t x :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuous.comp (continuous_id.prodMk continuous_const)

private lemma mem_primesLe_of_mem_primeFactors {n M : ℕ} (hn : n ≤ M) {p : ℕ}
    (hp : p ∈ n.primeFactors) :
    p ∈ (Finset.range (M + 1)).filter Nat.Prime := by
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := Nat.le_of_mem_primeFactors hp; omega, Nat.prime_of_mem_primeFactors hp⟩

private lemma mollifiedModel_dependsOn (g : HolomorphicNewform) (k : ℕ →₀ ℂ) (U N t : ℝ)
    (H : ℝ → ℝ → ℂ)
    (hk : ∀ u ∈ k.support, 0 < u ∧ (u : ℝ) ≤ U) (ξ ξ' : ℕ → ℂ)
    (h : ∀ p ∈ (Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime, ξ p = ξ' p) :
    finitePolynomialEval k (multiplicativeState ξ) * modelNumerator g N t H ξ =
      finitePolynomialEval k (multiplicativeState ξ') * modelNumerator g N t H ξ' := by
  unfold finitePolynomialEval modelNumerator
  congr 1
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnM : n ≤ ⌊max U (2 * N)⌋₊ := Nat.le_floor ((hk n hn).2.trans (le_max_left _ _))
    rw [multiplicativeState_congr_primeFactors
      (fun p hp => h p (mem_primesLe_of_mem_primeFactors hnM hp))]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnM : n ≤ ⌊max U (2 * N)⌋₊ :=
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_le_floor (le_max_right _ _))
    rw [multiplicativeState_congr_primeFactors
      (fun p hp => h p (mem_primesLe_of_mem_primeFactors hnM hp))]

private lemma primesLe_max_subset (U N : ℝ) :
    (Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  refine ⟨?_, hp.2⟩
  have : ⌊max U (2 * N)⌋₊ ≤ ⌊U⌋₊ + ⌊2 * N⌋₊ := by
    rcases max_cases U (2 * N) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  omega

/-! ### Sums over odd `r` and integrals against `Φ` -/

private lemma summable_odd_weighted {Φ : ℝ → ℝ} (hΦc : HasCompactSupport Φ) {D : ℝ} (hD : 0 < D)
    (X : ℤ → ℂ) :
    Summable (fun r : ℤ => if Odd r then ((Φ ((r : ℝ) / D) : ℝ) : ℂ) * X r else 0) := by
  obtain ⟨R, hR⟩ := hΦc.isCompact.isBounded.subset_closedBall 0
  apply summable_of_ne_finset_zero (s := Finset.Icc (-⌈R * D⌉) ⌈R * D⌉)
  intro r hr
  have hΦ0 : Φ ((r : ℝ) / D) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hD,
      div_le_iff₀ hD] at h1
    apply hr
    rw [Finset.mem_Icc, ← abs_le]
    have : (|r| : ℝ) ≤ ⌈R * D⌉ := h1.trans (Int.le_ceil _) |>.trans_eq' (by rfl)
    exact_mod_cast this
  simp [hΦ0]

private lemma integrable_weighted {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    {Y : ℝ → ℂ} (hY : Continuous Y) : Integrable (fun t => ((Φ t : ℝ) : ℂ) * Y t) := by
  refine (( Complex.continuous_ofReal.comp hΦ).mul hY).integrable_of_hasCompactSupport ?_
  exact (hΦc.comp_left Complex.ofReal_zero).mul_right (f' := Y)

private lemma tsum_add_four (f f₁ f₂ f₃ f₄ : ℤ → ℂ) (h₁ : Summable f₁) (h₂ : Summable f₂)
    (h₃ : Summable f₃) (h₄ : Summable f₄) (h : ∀ r, f r = f₁ r - f₂ r - f₃ r + f₄ r) :
    ∑' r, f r = ∑' r, f₁ r - ∑' r, f₂ r - ∑' r, f₃ r + ∑' r, f₄ r := by
  rw [tsum_congr h, Summable.tsum_add ((h₁.sub h₂).sub h₃) h₄, Summable.tsum_sub (h₁.sub h₂) h₃,
    Summable.tsum_sub h₁ h₂]

private lemma integral_add_four (c : ℂ) (F F₁ F₂ F₃ F₄ : ℝ → ℂ) (h₁ : Integrable F₁)
    (h₂ : Integrable F₂) (h₃ : Integrable F₃) (h₄ : Integrable F₄)
    (h : ∀ t, F t = F₁ t - F₂ t - F₃ t + F₄ t) :
    c * ∫ t, F t = c * (∫ t, F₁ t) - c * (∫ t, F₂ t) - c * (∫ t, F₃ t) + c * ∫ t, F₄ t := by
  have e : (fun t => F t) = fun t => (F₁ t - F₂ t - F₃ t) + F₄ t := funext h
  have i1 := integral_add ((h₁.sub h₂).sub h₃) h₄
  have i2 := integral_sub (h₁.sub h₂) h₃
  have i3 := integral_sub h₁ h₂
  simp only [Pi.sub_apply] at i1 i2
  rw [e, i1, i2, i3]
  ring

private lemma norm_sub_le_four {L R S₁ S₂ S₃ S₄ R₁ R₂ R₃ R₄ : ℂ} {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : ‖S₁ - R₁‖ ≤ x₁) (h₂ : ‖S₂ - R₂‖ ≤ x₂) (h₃ : ‖S₃ - R₃‖ ≤ x₃) (h₄ : ‖S₄ - R₄‖ ≤ x₄)
    (hL : L = S₁ - S₂ - S₃ + S₄) (hR : R = R₁ - R₂ - R₃ + R₄) :
    ‖L - R‖ ≤ x₁ + x₂ + x₃ + x₄ := by
  have : L - R = (S₁ - R₁) - (S₂ - R₂) - (S₃ - R₃) + (S₄ - R₄) := by rw [hL, hR]; ring
  rw [this]
  calc _ ≤ ‖(S₁ - R₁) - (S₂ - R₂) - (S₃ - R₃)‖ + ‖S₄ - R₄‖ := norm_add_le _ _
    _ ≤ ‖(S₁ - R₁) - (S₂ - R₂)‖ + ‖S₃ - R₃‖ + ‖S₄ - R₄‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖S₁ - R₁‖ + ‖S₂ - R₂‖ + ‖S₃ - R₃‖ + ‖S₄ - R₄‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by gcongr


end Mollifier

open Mollifier

/-- **Centered finite-mollifier transfer.** Same hypotheses and conventions as the homogeneous
transfer: for `𝖠_{g,C,I}(D,U,N,ε;k,H)` and `Φ` smooth with compact support in `I`,
`∑_{r odd} Φ(r/D) |K_r T_r(H) - 1|² = (D/2) ∫ Φ(t) 𝔼_int |K(ξ) T(t,ξ;H) - 1|² dt
  + O(B · 𝓔 · max{1, 𝓜(H)}²)`
with `B > 0` depending only on `g, C, I, Φ`. The expectation `𝔼_int` (with `S = ∅`) is taken over
the primes `p ≤ ⌊U⌋ + ⌊2N⌋`, which contain every coordinate on which `K` and `T` depend. -/
theorem transfer_centered (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ) (I : Set ℝ)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦI : tsupport Φ ⊆ I) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D U N eps : ℝ) (k : ℕ →₀ ℂ) (H : ℝ → ℝ → ℂ),
      TransferAdmissible g C I D U N eps k H →
        ‖(∑' r : ℤ, if Odd r then
              ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
                ((‖transferMollifier k r * transferNumerator g D N H r - 1‖ ^ 2 : ℝ) : ℂ)
            else 0) -
          ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
            integerPrimeExpectation ∅
              ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
              (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                  modelNumerator g N t H xi - 1‖ ^ 2 : ℝ) : ℂ))‖ ≤
          B * (transferError D U N eps * (max 1 (transferSeminorm H)) ^ 2) := by
  classical
  by_cases hI : IsCompact I ∧ I ⊆ Set.Ioi 0
  swap
  · exact ⟨1, one_pos, fun D U N eps k H h => absurd ⟨h.1, h.2.1⟩ hI⟩
  obtain ⟨hIc, hIp⟩ := hI
  obtain ⟨a, b, ha, hIab⟩ : ∃ a b : ℝ, 0 < a ∧ I ⊆ Set.Icc a b := by
    rcases I.eq_empty_or_nonempty with h | h
    · exact ⟨1, 1, one_pos, by simp [h]⟩
    · exact ⟨sInf I, sSup I, hIp (hIc.sInf_mem h),
        fun x hx => ⟨csInf_le hIc.bddBelow hx, le_csSup hIc.bddAbove hx⟩⟩
  have hII' : I ⊆ Set.Icc (a / 2) (b + 1) := fun x hx =>
    ⟨by linarith [(hIab hx).1], by linarith [(hIab hx).2]⟩
  have hI'p : Set.Icc (a / 2) (b + 1) ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le (half_pos ha) ht.1
  obtain ⟨B₁, hB₁, hB₁'⟩ :=
    transfer_uncentered hRP g (max C 1) (Set.Icc (a / 2) (b + 1)) Φ hΦ hΦc
  obtain ⟨K, hK⟩ :=
    transfer_bilinear hRP g (max C 1) (Set.Icc (a / 2) (b + 1)) Φ hΦ hΦc
  have hMs : 0 ≤ transferSeminorm (centeringWeight a b) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact norm_nonneg _)
  refine ⟨B₁ + |K| *
      (2 * transferSeminorm (centeringWeight a b) + transferSeminorm (centeringWeight a b) ^ 2)
    + 1, by positivity, ?_⟩
  intro D U N eps k H hadm
  have hadm' := transferAdmissible_mono hadm (le_max_left C 1) hII' isCompact_Icc hI'p
  have hadmA := admissible_centeringWeight (b := b) hadm (le_max_right C 1) ha
  have hD : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hadm.2.2.2.1
  have hN1 : 1 ≤ N := hadm.2.2.2.2.2.1
  have hk : ∀ u ∈ k.support, 0 < u ∧ (u : ℝ) ≤ U := fun u hu =>
    ⟨(hadm.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1, (hadm.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).2.1⟩
  have hkA : ∀ u ∈ centeringMollifier.support, 0 < u ∧ (u : ℝ) ≤ U := fun u hu =>
    ⟨(hadmA.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1, (hadmA.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).2.1⟩
  have e1 := hB₁' D U N eps k H hadm'
  have e2 := hK D U N eps k centeringMollifier H (centeringWeight a b) hadm' hadmA
  have e3 := hK D U N eps centeringMollifier k (centeringWeight a b) H hadmA hadm'
  have e4 := hK D U N eps centeringMollifier centeringMollifier (centeringWeight a b)
      (centeringWeight a b) hadmA hadmA
  have hψΦ : ∀ t, Φ t ≠ 0 → bumpT a b t = 1 := fun t ht =>
    bumpT_eq_one ha (hIab (hΦI (subset_tsupport _ ht))).1 (hIab (hΦI (subset_tsupport _ ht))).2
  have hHc := continuous_centeringWeight_slice hadm
  have hHAc := continuous_centeringWeight_slice hadmA
  have hPP := primesLe_max_subset U N
  refine le_trans (norm_sub_le_four e1 e2 e3 e4 ?_ ?_) ?_
  · -- the sums over odd `r`
    refine tsum_add_four _ _ _ _ _ (summable_odd_weighted hΦc hD _) (summable_odd_weighted hΦc hD _)
      (summable_odd_weighted hΦc hD _) (summable_odd_weighted hΦc hD _) ?_
    intro r
    split_ifs with hr
    · by_cases h0 : Φ ((r : ℝ) / D) = 0
      · simp [h0]
      · have hb :
            transferMollifier centeringMollifier r * transferNumerator g D N (centeringWeight a b) r
                = 1 := by
          rw [transferMollifier_centeringMollifier, transferNumerator_centeringWeight g D N a b hN1,
              hψΦ _ h0]
          simp
        rw [hb]
        have key : ∀ z : ℂ, ((‖z - 1‖ ^ 2 : ℝ) : ℂ) =
            ((‖z‖ ^ 2 : ℝ) : ℂ) - z - (starRingEnd ℂ) z + 1 := by
          intro z
          push_cast
          rw [← Complex.mul_conj', ← Complex.mul_conj', map_sub, map_one]
          ring
        rw [key]
        simp only [map_one, mul_one, one_mul]
        ring
    · simp
  · -- the integrals
    refine integral_add_four _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · exact integrable_weighted hΦ.continuous hΦc
        (continuous_integerPrimeExpectation _ _ _ _ fun ξ =>
        Complex.continuous_ofReal.comp ((continuous_mollifiedModel g N k H hHc ξ).norm.pow 2))
    · exact integrable_weighted hΦ.continuous hΦc
        (continuous_integerPrimeExpectation _ _ _ _ fun ξ =>
        (continuous_mollifiedModel g N k H hHc ξ).mul
          (Complex.continuous_conj.comp (continuous_mollifiedModel g N _ _ hHAc ξ)))
    · exact integrable_weighted hΦ.continuous hΦc
        (continuous_integerPrimeExpectation _ _ _ _ fun ξ =>
        (continuous_mollifiedModel g N _ _ hHAc ξ).mul
          (Complex.continuous_conj.comp (continuous_mollifiedModel g N k H hHc ξ)))
    · exact integrable_weighted hΦ.continuous hΦc
        (continuous_integerPrimeExpectation _ _ _ _ fun ξ =>
        (continuous_mollifiedModel g N _ _ hHAc ξ).mul
          (Complex.continuous_conj.comp (continuous_mollifiedModel g N _ _ hHAc ξ)))
    · intro t
      by_cases h0 : Φ t = 0
      · simp [h0]
      · have hB : ∀ ξ : ℕ → ℂ, finitePolynomialEval centeringMollifier (multiplicativeState ξ) *
            modelNumerator g N t (centeringWeight a b) ξ = 1 := by
          intro ξ
          rw [eval_centeringMollifier, modelNumerator_centeringWeight g N t a b hN1, hψΦ t h0]
          simp
        simp only [hB, map_one, mul_one, one_mul]
        rw [integerPrimeExpectation_normSq_sub_one,
          integerPrimeExpectation_eq_of_subset
              (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            modelNumerator g N t H ξ) (mollifiedModel_dependsOn g k U N t H hk) hPP,
          integerPrimeExpectation_eq_of_subset (fun ξ => (starRingEnd ℂ)
            (finitePolynomialEval k (multiplicativeState ξ) * modelNumerator g N t H ξ))
            (fun ξ ξ' h => by rw [mollifiedModel_dependsOn g k U N t H hk ξ ξ' h]) hPP,
          integerPrimeExpectation_const]
        ring
  · -- the final constant
    have hE : 0 ≤ transferError D U N eps := transferError_nonneg hadm
    have hM : 0 ≤ transferSeminorm H := transferSeminorm_nonneg H
    set E := transferError D U N eps
    set M := transferSeminorm H
    set Ms := transferSeminorm (centeringWeight a b)
    set m := max 1 M
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMm : M ≤ m := le_max_right _ _
    have hm2 : m ≤ m ^ 2 := by nlinarith
    have hM2 : M ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hM hMm 2
    have hEm : 0 ≤ E * m ^ 2 := by positivity
    have t1 : B₁ * (E * M ^ 2) ≤ B₁ * (E * m ^ 2) := by gcongr
    have t2 : K * E * M * Ms ≤ |K| * Ms * (E * m ^ 2) := by
      calc K * E * M * Ms ≤ |K| * (E * M * Ms) := by
            rw [show K * E * M * Ms = K * (E * M * Ms) by ring]
            exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (E * m ^ 2 * Ms) := by gcongr; linarith
        _ = _ := by ring
    have t3 : K * E * Ms * M ≤ |K| * Ms * (E * m ^ 2) := by
      calc K * E * Ms * M = K * E * M * Ms := by ring
        _ ≤ _ := t2
    have t4 : K * E * Ms * Ms ≤ |K| * Ms ^ 2 * (E * m ^ 2) := by
      calc K * E * Ms * Ms ≤ |K| * (E * Ms * Ms) := by
            rw [show K * E * Ms * Ms = K * (E * Ms * Ms) by ring]
            exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (E * m ^ 2 * Ms * Ms) := by
            gcongr; nlinarith
        _ = _ := by ring
    nlinarith [abs_nonneg K]


end AnalyticRankExpDecay

end
