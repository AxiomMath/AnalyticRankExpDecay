module


import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Topology.Algebra.InfiniteSum.Field

import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.PhragmenLindelof
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.Twists.Convexity
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.OrderOne
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
public import AnalyticRankExpDecay.Basic
import Mathlib.CategoryTheory.Category.Init

/-!
# The sign coordinate of the Kronecker character and polynomial growth of primitive twists

Two ingredients of the contour shift in the full finite-mollifier mean square. For `n₀` coprime to
`2 q_g` the character `χ_{sr}(n₀)` splits as `χ_{8r}(n₀) χ_{8s}(n₀)`: both sides are products of
local Kronecker symbols, and `χ_8(n₀)² = 1`. The primitive twists `L(z, g ⊗ χ_Δ)` grow at most
like `(1 + |Im z|)²` on the strip `1/2 ≤ Re z ≤ 3`: the convexity bound on `Re z = 1/2`, the
Euler product bound `|L(z)| ≤ ζ(Re z)²` on `Re z = 3` and an a priori Gaussian bound from the
order-one completion feed the Phragmén–Lindelöf principle.

## Main results

* `quadraticCharacter_mul_eq_of_coprime`: `χ_{sr}(n₀) = χ_{8r}(n₀) χ_{8s}(n₀)` for
  `(n₀, 2 q_g) = 1`.
* `exists_norm_twistL_le_of_mem_strip`: `|L(z, g ⊗ χ_Δ)| ≤ C (1 + |Im z|)²` for `1/2 ≤ Re z ≤ 3`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
* *Exponential tails for analytic ranks of quadratic twists*, §5.4 (restriction to a fixed
  congruence class).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set MeasureTheory Filter

open scoped Topology Interval

/-! ### Numerator multiplicativity of the Kronecker character -/

/-- The local Kronecker value is `±1` (or `0` when `p ∣ Δ`); in particular its square is `1`
away from `p ∣ Δ`. -/
private lemma kroneckerLocal_sq (Δ : ℤ) (p : ℕ) :
    kroneckerLocal Δ p ^ 2 = if (p : ℤ) ∣ Δ then 0 else 1 := by
  by_cases hp : p = 2
  · subst p
    unfold kroneckerLocal
    by_cases hd : Δ % 2 = 0
    · have hdiv : (2 : ℤ) ∣ Δ := by
        exact Int.dvd_iff_emod_eq_zero.mpr hd
      simp [hd, hdiv]
    · have hndiv : ¬ (2 : ℤ) ∣ Δ := by
        intro h
        exact hd (Int.dvd_iff_emod_eq_zero.mp h)
      simp [hd, hndiv]
  · unfold kroneckerLocal
    simp only [ite_eq_right hp]
    split_ifs <;> norm_num

/-- For odd `n`, the value of `χ_8(n)` is `±1`, hence its square is `1`. -/
private lemma quadraticCharacter_eight_sq {n : ℕ} (hn2 : Nat.Coprime n 2) :
    quadraticCharacter 8 (n : ℤ) ^ 2 = 1 := by
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact (by norm_num : ¬ Nat.Coprime 0 2) hn2
  have hval : quadraticCharacter 8 (n : ℤ) =
      n.factorization.prod (fun p a => kroneckerLocal 8 p ^ a) := by
    unfold quadraticCharacter
    simp [hn0]
  rw [hval, pow_two, ← Finsupp.prod_mul]
  calc
    n.factorization.prod (fun p a => (kroneckerLocal 8 p ^ a) * (kroneckerLocal 8 p ^ a))
        = n.factorization.prod (fun p a => 1) := by
          apply Finsupp.prod_congr
          intro p hp
          have hp_pf : p ∈ n.primeFactors := by simpa [Nat.support_factorization] using hp
          have hpp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
          have hpd : p ∣ n := (Nat.mem_primeFactors.mp hp_pf).2.1
          have hcotwo : Nat.Coprime p 2 := hn2.of_dvd_left hpd
          have hp2 : p ≠ 2 := by
            intro h
            exact (by norm_num : ¬ Nat.Coprime 2 2) (by simp [h] at hcotwo)
          have hnot_dvd_8 : ¬ (p : ℤ) ∣ 8 := by
            intro h
            have hnat : p ∣ 8 := by simpa using Int.natAbs_dvd_natAbs.mpr h
            have hp_dvd_2 : ¬ p ∣ 2 := (Nat.Prime.coprime_iff_not_dvd hpp).mp hcotwo
            have htwo : p ∣ 2 := by
              rw [show 8 = 2 ^ 3 by norm_num] at hnat
              exact Nat.Prime.dvd_of_dvd_pow hpp hnat
            exact hp_dvd_2 htwo
          have hx2 : kroneckerLocal 8 p ^ 2 = 1 := by
            rw [kroneckerLocal_sq 8 p]
            simp [hnot_dvd_8]
          calc
            (kroneckerLocal 8 p ^ n.factorization p) * (kroneckerLocal 8 p ^ n.factorization p)
                = (kroneckerLocal 8 p ^ n.factorization p) ^ 2 := by ring
            _ = (kroneckerLocal 8 p ^ 2) ^ n.factorization p := by
                  rw [← pow_mul, Nat.mul_comm, pow_mul]
            _ = 1 := by simp [hx2]
    _ = 1 := Finsupp.prod_fun_one n.factorization

/-- `kroneckerLocal` at numerator `0` is `0`. -/
private lemma kroneckerLocal_zero (p : ℕ) : kroneckerLocal 0 p = 0 := by
  unfold kroneckerLocal
  by_cases hp : p = 2
  · subst p
    norm_num
  · simp [hp]

/-- `χ_0(n) = 1` when `n = 1`, and is `0` otherwise (so the zero-numerator edge cases of
the sign-coordinate identity collapse). -/
private lemma quadraticCharacter_zero_left_natCast (n : ℕ) (hn : n ≠ 0) :
    quadraticCharacter 0 (n : ℤ) = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst n
    simp [quadraticCharacter]
  · have hval : quadraticCharacter 0 (n : ℤ) =
        n.factorization.prod (fun p a => kroneckerLocal 0 p ^ a) := by
      unfold quadraticCharacter
      simp [hn]
    have hprod : n.factorization.prod (fun p a => kroneckerLocal 0 p ^ a) = 0 := by
      obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      have hsupp : p ∈ n.factorization.support := by
        simp [Nat.support_factorization, hpprime, hpdvd, hn]
      have hfac : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hsupp
      refine Finsupp.prod_eq_zero_iff.mpr ⟨p, hsupp, ?_⟩
      rw [kroneckerLocal_zero]
      simp [hfac]
    rw [hval, hprod]
    simp [hn1]

/-- The character at `1` is trivial. -/
lemma quadraticCharacter_one (a : ℤ) : quadraticCharacter a (1 : ℤ) = 1 := by
  simp [quadraticCharacter]

/-- For `n₀` coprime to `2 q_g`, `χ_{sr}(n₀) = χ_{8r}(n₀) χ_{8s}(n₀)` (all `s, r ∈ ℤ`; §5.4 of
*Exponential tails for analytic ranks of quadratic twists* needs only `s = ±1` and `r ≥ 1`). -/
theorem quadraticCharacter_mul_eq_of_coprime (g : HolomorphicNewform) (s r : ℤ) {n0 : ℕ}
    (hn0 : Nat.Coprime n0 (2 * level g)) :
    quadraticCharacter (s * r) (n0 : ℤ) =
      quadraticCharacter (8 * r) (n0 : ℤ) * quadraticCharacter (8 * s) (n0 : ℤ) := by
  have hn2 : Nat.Coprime n0 2 := hn0.of_dvd_right (dvd_mul_right 2 (level g))
  have hn0' : n0 ≠ 0 := by
    intro h
    subst n0
    exact (by norm_num : ¬ Nat.Coprime 0 2) hn2
  by_cases hs : s = 0
  · -- `s = 0`: the identity reduces to `χ_0 = χ_0 · χ_{8r}`
    subst s
    calc
      quadraticCharacter (0 * r) (n0 : ℤ)
          = quadraticCharacter 0 (n0 : ℤ) := by simp
      _ = (if n0 = 1 then 1 else 0) := quadraticCharacter_zero_left_natCast n0 hn0'
      _ = quadraticCharacter 0 (n0 : ℤ) * quadraticCharacter (8 * r) (n0 : ℤ) := by
            by_cases hn1 : n0 = 1
            · subst n0
              simp [quadraticCharacter_one]
            · have hzero : quadraticCharacter 0 (n0 : ℤ) = 0 := by
                simpa [hn1] using quadraticCharacter_zero_left_natCast n0 hn0'
              simp [hzero, hn1]
      _ = quadraticCharacter (8 * r) (n0 : ℤ) * quadraticCharacter (8 * 0) (n0 : ℤ) := by
            rw [show (8 * 0 : ℤ) = 0 by norm_num]
            exact (mul_comm (quadraticCharacter (8 * r) (n0 : ℤ))
              (quadraticCharacter 0 (n0 : ℤ))).symm
  · have h80 : (8 : ℤ) ≠ 0 := by norm_num
    by_cases hr : r = 0
    · -- `r = 0`, `s ≠ 0`
      subst r
      calc
        quadraticCharacter (s * 0) (n0 : ℤ) = quadraticCharacter 0 (n0 : ℤ) := by simp
        _ = (if n0 = 1 then 1 else 0) := quadraticCharacter_zero_left_natCast n0 hn0'
        _ = quadraticCharacter (8 * 0) (n0 : ℤ) * quadraticCharacter (8 * s) (n0 : ℤ) := by
              by_cases hn1 : n0 = 1
              · subst n0
                simp [quadraticCharacter_one]
              · have hzero : quadraticCharacter 0 (n0 : ℤ) = 0 := by
                  simpa [hn1] using quadraticCharacter_zero_left_natCast n0 hn0'
                simp [hzero, hn1]
    · -- both `s ≠ 0` and `r ≠ 0`
      have h8sq : quadraticCharacter 8 (n0 : ℤ) ^ 2 = 1 := quadraticCharacter_eight_sq hn2
      have hsr : quadraticCharacter (s * r) (n0 : ℤ) =
          quadraticCharacter s (n0 : ℤ) * quadraticCharacter r (n0 : ℤ) :=
        quadraticCharacter_mul hs hr (n0 : ℤ)
      have h8r : quadraticCharacter (8 * r) (n0 : ℤ) =
          quadraticCharacter 8 (n0 : ℤ) * quadraticCharacter r (n0 : ℤ) :=
        quadraticCharacter_mul h80 hr (n0 : ℤ)
      have h8s : quadraticCharacter (8 * s) (n0 : ℤ) =
          quadraticCharacter 8 (n0 : ℤ) * quadraticCharacter s (n0 : ℤ) :=
        quadraticCharacter_mul h80 hs (n0 : ℤ)
      calc
        quadraticCharacter (s * r) (n0 : ℤ)
            = quadraticCharacter s (n0 : ℤ) * quadraticCharacter r (n0 : ℤ) := hsr
        _ = quadraticCharacter r (n0 : ℤ) * quadraticCharacter s (n0 : ℤ) := by ring
        _ = (quadraticCharacter 8 (n0 : ℤ) ^ 2) *
              (quadraticCharacter r (n0 : ℤ) * quadraticCharacter s (n0 : ℤ)) := by
              rw [h8sq, one_mul]
        _ = (quadraticCharacter 8 (n0 : ℤ) * quadraticCharacter r (n0 : ℤ)) *
              (quadraticCharacter 8 (n0 : ℤ) * quadraticCharacter s (n0 : ℤ)) := by ring
        _ = quadraticCharacter (8 * r) (n0 : ℤ) *
              quadraticCharacter (8 * s) (n0 : ℤ) := by rw [h8r, h8s]

/-! ### Polynomial growth of the primitive twists on `1/2 ≤ Re z ≤ 3` -/

private theorem real_hasProd_le {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (hf : HasProd f a)
    (hg : HasProd g b) (h0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : a ≤ b :=
  le_of_tendsto_of_tendsto' hf hg fun s => by
    apply Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hfg i)

/-- The reciprocal local factor is bounded by `(1 - |X|)^{-2}` (Satake parameters `≤ 1`). -/
private theorem norm_inv_eval_reciprocalLocalPolynomial_le (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) {X : ℂ} (hX : ‖X‖ < 1) :
    ‖((reciprocalLocalPolynomial h p).eval X)⁻¹‖ ≤ ((1 - ‖X‖) ^ 2)⁻¹ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one h p hp
  set lam : ℂ := ((normalizedHeckeCoeff h p : ℝ) : ℂ) with hlam
  set c : ℂ := if p ∣ level h then 0 else 1 with hc
  set r : ℂ := (lam ^ 2 - 4 * c) ^ (1 / 2 : ℂ) with hr
  have hr2 : r ^ 2 = lam ^ 2 - 4 * c := by
    have := Complex.cpow_nat_inv_pow (lam ^ 2 - 4 * c) (n := 2) (by norm_num)
    rw [hr, one_div]
    exact_mod_cast this
  have heval : (reciprocalLocalPolynomial h p).eval X =
      (1 - satakeAlpha h p * X) * (1 - satakeBeta h p * X) := by
    have hαβ : satakeAlpha h p = (lam + r) / 2 := rfl
    have hββ : satakeBeta h p = (lam - r) / 2 := rfl
    rw [hαβ, hββ]
    simp only [reciprocalLocalPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    have hc' : (Polynomial.eval X (if p ∣ level h then (0 : Polynomial ℂ) else 1)) = c := by
      rw [hc]; split_ifs <;> simp
    rw [hc']
    linear_combination (X ^ 2 / 4) * hr2
  have h1 (γ : ℂ) (hγ : ‖γ‖ ≤ 1) : 1 - ‖X‖ ≤ ‖1 - γ * X‖ := by
    have := norm_sub_norm_le (1 : ℂ) (γ * X)
    rw [norm_one, norm_mul] at this
    have : ‖γ‖ * ‖X‖ ≤ ‖X‖ := by nlinarith [norm_nonneg X]
    linarith
  have hX0 : 0 < 1 - ‖X‖ := by linarith
  rw [heval, norm_inv, norm_mul]
  apply inv_anti₀ (by positivity)
  rw [sq]
  exact mul_le_mul (h1 _ hα) (h1 _ hβ) hX0.le (norm_nonneg _)

/-- The Euler product bound `|L(z, h)| ≤ |ζ(Re z)|²` for `Re z > 1`. -/
private theorem norm_unitaryL_le_zeta_sq (hRP : RamanujanPetersson) (h : HolomorphicNewform) {z : ℂ}
    (hz : 1 < z.re) : ‖unitaryL h z‖ ≤ ‖riemannZeta (z.re : ℂ)‖ ^ 2 := by
  have hp := (unitaryL_hasProd_euler hRP h z hz).1.norm
  have hzr : 1 < ((z.re : ℂ)).re := by simpa using hz
  have hζ := (riemannZeta_eulerProduct_hasProd hzr).norm
  have hsq := hζ.mul hζ
  rw [sq]
  refine real_hasProd_le hp hsq (fun _ => norm_nonneg _) fun p => ?_
  have hpp := p.prop
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hpp.one_lt
  have hXn : ‖((p : ℕ) : ℂ) ^ (-z)‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
    simp
  have hX1 : ((p : ℕ) : ℝ) ^ (-z.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hb := norm_inv_eval_reciprocalLocalPolynomial_le hRP h hpp
    (X := ((p : ℕ) : ℂ) ^ (-z)) (by rw [hXn]; exact hX1)
  rw [hXn] at hb
  refine hb.trans (le_of_eq ?_)
  have he : (1 - ((p : ℕ) : ℂ) ^ (-((z.re : ℝ) : ℂ))) =
      (((1 - ((p : ℕ) : ℝ) ^ (-z.re)) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hpos : 0 < 1 - ((p : ℕ) : ℝ) ^ (-z.re) := by linarith
  rw [he, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, sq, mul_inv]

private theorem Gamma_add_nat_eq {u : ℂ} (hu : ∀ j : ℕ, u + j ≠ 0) (n : ℕ) :
    Complex.Gamma (u + n) = Complex.Gamma u * ∏ j ∈ Finset.range n, (u + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hu n), ih]
    ring

/-- `|1/Γ(w)| ≪ e^{π |Im w|}` on a vertical strip of positive real parts, for `|Im w| ≥ 1`. -/
private theorem norm_inv_Gamma_le {a b : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 1 ≤ |w.im| →
      ‖(Complex.Gamma w)⁻¹‖ ≤ K * Real.exp (Real.pi * |w.im|) := by
  set n : ℕ := ⌈b⌉₊ + 1 with hn
  have hnb : b < n := by
    have := Nat.le_ceil b
    rw [hn]; push_cast; linarith
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 - b + n) (1 - a + n)) := by
    intro x hx
    apply (Real.differentiableAt_Gamma _).continuousAt.continuousWithinAt
    intro m hm
    have : 0 < x := by linarith [hx.1]
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max K₀ 0 / Real.pi, by positivity, ?_⟩
  intro w hwa hwb hwi
  have hw0 : Complex.Gamma w ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hsin : Complex.sin (Real.pi * w) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have h0 : w.im = 0 := by
      have := congrArg Complex.im hk
      simpa [Real.pi_ne_zero] using this
    rw [h0, abs_zero] at hwi
    linarith
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hinv : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin
      (Real.pi * w) / Real.pi := by
    field_simp
    rw [hrefl]
    field_simp
  set u : ℂ := 1 - w with hu
  have huj : ∀ j : ℕ, 1 ≤ ‖u + j‖ := by
    intro j
    have : (u + j).im = -w.im := by rw [hu]; simp
    calc (1 : ℝ) ≤ |w.im| := hwi
      _ = |(u + j).im| := by rw [this, abs_neg]
      _ ≤ ‖u + j‖ := Complex.abs_im_le_norm _
  have hu0 : ∀ j : ℕ, u + j ≠ 0 := fun j h => by
    have := huj j; rw [h, norm_zero] at this; linarith
  have hGu : ‖Complex.Gamma u‖ ≤ Real.Gamma (1 - w.re + n) := by
    have he := Gamma_add_nat_eq hu0 n
    have hp : 1 ≤ ‖∏ j ∈ Finset.range n, (u + j)‖ := by
      rw [norm_prod]
      calc (1 : ℝ) = ∏ _j ∈ Finset.range n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => huj j)
    have hre : 0 < (u + n).re := by rw [hu]; simp; linarith
    have hb := Complex.Gamma.norm_le_Gamma_re hre
    have hre' : (u + n).re = 1 - w.re + n := by rw [hu]; simp
    rw [hre', he, norm_mul] at hb
    nlinarith [norm_nonneg (Complex.Gamma u)]
  have hGb : Real.Gamma (1 - w.re + n) ≤ max K₀ 0 := by
    have := hK₀ (1 - w.re + n) ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hs := PhragmenLindelof.norm_sin_le_exp (Real.pi * w)
  have him : |((Real.pi : ℂ) * w).im| = Real.pi * |w.im| := by
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [him] at hs
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  calc ‖Complex.Gamma u‖ * ‖Complex.sin (Real.pi * w)‖
      ≤ max K₀ 0 * Real.exp (Real.pi * |w.im|) :=
        mul_le_mul (hGu.trans hGb) hs (norm_nonneg _) (le_max_right _ _)
    _ = max K₀ 0 / Real.pi * Real.exp (Real.pi * |w.im|) * Real.pi := by
        field_simp

/-- An a priori (order-two Gaussian) growth bound for the twists on the strip, from the order-one
completion and the Gamma factor. -/
private theorem twistL_apriori (g : HolomorphicNewform) {Δ : ℤ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 → 1 ≤ |z.im| →
      ‖twistL g Δ z‖ ≤ B * Real.exp (B * (1 + |z.im|) ^ 2) := by
  obtain ⟨_, hord⟩ := entireOrderAtMostOne_primitiveCentralCompletion g Δ
  obtain ⟨K, hK⟩ := hord (1 / 2) (by norm_num)
  set k : ℝ := (weight g : ℝ) with hk
  have hk2 : (2 : ℝ) ≤ k := by
    rw [hk]; exact_mod_cast g.two_le_k
  obtain ⟨Kg, hKg0, hKg⟩ := norm_inv_Gamma_le (a := k / 2) (b := k / 2 + 5 / 2) (by linarith)
  set Q : ℝ := Real.sqrt (level (primitiveTwist g Δ) : ℝ) / (2 * Real.pi) with hQ
  have hlev : (1 : ℝ) ≤ level (primitiveTwist g Δ) := by
    have := (primitiveTwist g Δ).one_le_q
    unfold level; exact_mod_cast this
  have hQ0 : 0 < Q := by
    rw [hQ]; apply div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  set K' : ℝ := max K 0 with hK'
  set Bc : ℝ := K' * ‖Complex.Gamma ((weight g : ℂ) / 2)‖ * Kg * (1 + Q ^ (-(5 / 2 : ℝ))) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨Bc + 16 * K' + Real.pi + 1, by positivity, ?_⟩
  intro z hz1 hz2 hzi
  set z' : ℂ := z - 1 / 2 with hz'
  have hz're : z'.re = z.re - 1 / 2 := by rw [hz']; simp
  have hz'im : z'.im = z.im := by rw [hz']; simp
  have hpos : 0 < ((weight g : ℂ) / 2 + z').re := by
    have : ((weight g : ℂ) / 2 + z').re = k / 2 + z'.re := by rw [hk]; simp
    rw [this]; linarith
  have hrel := primitiveCentralCompletion_eq_gamma_mul_twistL g (Delta := Δ) hpos
  have hzz : (1 / 2 : ℂ) + z' = z := by rw [hz']; ring
  rw [hzz] at hrel
  have hQc : ((Q : ℝ) : ℂ) ^ z' ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and]
    intro h
    exact absurd h (by exact_mod_cast hQ0.ne')
  have hG0 : Complex.Gamma ((weight g : ℂ) / 2 + z') ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [show (-(m : ℂ)).re = -(m : ℝ) by simp] at this
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hGk : Complex.Gamma ((weight g : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) < (weight g : ℝ) / 2 := by linarith
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have htw : twistL g Δ z = primitiveCentralCompletion g Δ z' *
      Complex.Gamma ((weight g : ℂ) / 2) * (Complex.Gamma ((weight g : ℂ) / 2 + z'))⁻¹ *
        (((Q : ℝ) : ℂ) ^ z')⁻¹ := by
    rw [hrel]
    simp only [← hQ]
    generalize Complex.Gamma ((weight g : ℂ) / 2 + z') = Gw at hG0 ⊢
    generalize Complex.Gamma ((weight g : ℂ) / 2) = Gk at hGk ⊢
    generalize ((Q : ℝ) : ℂ) ^ z' = A at hQc ⊢
    have e : A * (Gw / Gk) * twistL g Δ z * Gk * Gw⁻¹ * A⁻¹ =
        twistL g Δ z * (A * A⁻¹) * (Gw * Gw⁻¹) * (Gk * Gk⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hQc, mul_inv_cancel₀ hG0, mul_inv_cancel₀ hGk]
    ring
  -- the four factors
  have hz'n : ‖z'‖ ≤ 4 * (1 + |z.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im z'
    rw [hz're, hz'im] at this
    have : |z.re - 1 / 2| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_nonneg z.im]
  have h1 : ‖primitiveCentralCompletion g Δ z'‖ ≤ K' * Real.exp (16 * K' * (1 + |z.im|) ^ 2) := by
    refine (hK z').trans ?_
    have hb : ‖z'‖ ^ (1 + 1 / 2 : ℝ) ≤ 16 * (1 + |z.im|) ^ 2 := by
      have h4 : 1 ≤ 4 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
      calc ‖z'‖ ^ (1 + 1 / 2 : ℝ) ≤ (4 * (1 + |z.im|)) ^ (1 + 1 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hz'n (by norm_num)
        _ ≤ (4 * (1 + |z.im|)) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
        _ = 16 * (1 + |z.im|) ^ 2 := by rw [Real.rpow_two]; ring
    calc K * Real.exp (K * ‖z'‖ ^ (1 + 1 / 2 : ℝ))
        ≤ K' * Real.exp (K' * (16 * (1 + |z.im|) ^ 2)) := by
          apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (le_max_right _ _)
          apply Real.exp_le_exp.mpr
          calc K * ‖z'‖ ^ (1 + 1 / 2 : ℝ) ≤ K' * ‖z'‖ ^ (1 + 1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ K' * (16 * (1 + |z.im|) ^ 2) :=
                mul_le_mul_of_nonneg_left hb (le_max_right _ _)
      _ = _ := by ring_nf
  have h3 : ‖(Complex.Gamma ((weight g : ℂ) / 2 + z'))⁻¹‖ ≤
      Kg * Real.exp (Real.pi * (1 + |z.im|) ^ 2) := by
    have hw := hKg ((weight g : ℂ) / 2 + z') (by rw [hk]; simp [hz're]; linarith)
      (by rw [hk]; simp [hz're]; linarith) (by simpa [hz'im] using hzi)
    refine hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKg0)
    have : ((weight g : ℂ) / 2 + z').im = z.im := by simp [hz'im]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    nlinarith [abs_nonneg z.im]
  have h4 : ‖(((Q : ℝ) : ℂ) ^ z')⁻¹‖ ≤ 1 + Q ^ (-(5 / 2 : ℝ)) := by
    rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hQ0, ← Real.rpow_neg hQ0.le, hz're]
    rcases le_total 1 Q with hQ1 | hQ1
    · have : Q ^ (-(z.re - 1 / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
      linarith [Real.rpow_nonneg hQ0.le (-(5 / 2 : ℝ))]
    · have : Q ^ (-(z.re - 1 / 2)) ≤ Q ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hQ0 hQ1 (by linarith)
      linarith
  rw [htw, norm_mul, norm_mul, norm_mul]
  have hE : 0 ≤ (1 + |z.im|) ^ 2 := by positivity
  calc ‖primitiveCentralCompletion g Δ z'‖ * ‖Complex.Gamma ((weight g : ℂ) / 2)‖ *
        ‖(Complex.Gamma ((weight g : ℂ) / 2 + z'))⁻¹‖ * ‖(((Q : ℝ) : ℂ) ^ z')⁻¹‖
      ≤ (K' * Real.exp (16 * K' * (1 + |z.im|) ^ 2)) * ‖Complex.Gamma ((weight g : ℂ) / 2)‖ *
        (Kg * Real.exp (Real.pi * (1 + |z.im|) ^ 2)) * (1 + Q ^ (-(5 / 2 : ℝ))) := by
        gcongr
    _ = Bc * Real.exp ((16 * K' + Real.pi) * (1 + |z.im|) ^ 2) := by
        rw [hBc, add_mul, Real.exp_add]; ring
    _ ≤ (Bc + 16 * K' + Real.pi + 1) * Real.exp
        ((Bc + 16 * K' + Real.pi + 1) * (1 + |z.im|) ^ 2) := by
        have hK'0 : 0 ≤ K' := le_max_right _ _
        have hpi := Real.pi_pos
        apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) hE)) (Real.exp_pos _).le (by positivity)

private theorem one_add_sq_le_two_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 2 ≤ 2 * Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx
  nlinarith

/-- The primitive twists grow at most quadratically in the height on `1/2 ≤ Re z ≤ 3`
(convexity on `Re z = 1/2`, the Euler product on `Re z = 3`, Phragmén–Lindelöf in between). -/
theorem exists_norm_twistL_le_of_mem_strip (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {Δ : ℤ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 →
      ‖twistL g Δ z‖ ≤ C * (1 + |z.im|) ^ 2 := by
  obtain ⟨Cc, hCc⟩ := hRP.exists_norm_twistL_le g Δ (1 / 2) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := twistL_apriori g
  have hent : Differentiable ℂ (twistL g Δ) := differentiable_twistL g Δ
  set G : ℂ → ℂ := fun z => twistL g Δ z / (z + 1) ^ 2 with hGdef
  set C₀ : ℝ := 4 * max Cc 0 + ‖riemannZeta ((3 : ℝ) : ℂ)‖ ^ 2 with hC₀
  have hz1 : ∀ z : ℂ, 1 / 2 ≤ z.re → 3 / 2 ≤ ‖z + 1‖ := by
    intro z hz
    have := Complex.re_le_norm (z + 1)
    simp at this
    linarith
  have hz1' : ∀ z : ℂ, 1 / 2 ≤ z.re → (1 + |z.im|) / 2 ≤ ‖z + 1‖ := by
    intro z hz
    have h1 := hz1 z hz
    have h2 : |z.im| ≤ ‖z + 1‖ := by
      have := Complex.abs_im_le_norm (z + 1)
      simpa using this
    rcases le_total |z.im| (3 / 2) with h | h <;> linarith
  have hGd : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
    intro z hz
    apply ((hent z).div ((differentiableAt_id.add_const 1).pow 2) _).differentiableWithinAt
    apply pow_ne_zero
    intro h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) < z.re := hz
    linarith
  have hPL : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 → ‖G z‖ ≤ C₀ := by
    intro z hza hzb
    apply PhragmenLindelof.vertical_strip (a := 1 / 2) (b := 3) _ _ _ _ hza hzb
    · apply DifferentiableOn.diffContOnCl
      rw [Complex.closure_preimage_re, closure_Ioo (by norm_num)]
      exact hGd.mono fun w hw => by
        have := hw.1
        change 0 < w.re
        linarith
    · refine ⟨1, by
        have := Real.pi_gt_three
        rw [lt_div_iff₀ (by norm_num)]
        linarith, 2 * B, ?_⟩
      apply Asymptotics.IsBigO.of_bound B
      have h1 : ∀ᶠ w in Filter.comap (abs ∘ Complex.im) atTop, 1 ≤ |w.im| :=
        (eventually_ge_atTop (1 : ℝ)).comap _
      have h2 : ∀ᶠ w in 𝓟 (Complex.re ⁻¹' Ioo (1 / 2 : ℝ) 3),
          w ∈ Complex.re ⁻¹' Ioo (1 / 2 : ℝ) 3 :=
        eventually_principal.mpr fun _ h => h
      filter_upwards [h1.filter_mono inf_le_left, h2.filter_mono inf_le_right] with w hw1 hw2
      have hwa : 1 / 2 ≤ w.re := hw2.1.le
      have hwb : w.re ≤ 3 := hw2.2.le
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hn : 1 ≤ ‖(w + 1) ^ 2‖ := by
        rw [norm_pow]
        have := hz1 w hwa
        nlinarith
      calc ‖G w‖ = ‖twistL g Δ w‖ / ‖(w + 1) ^ 2‖ := by rw [hGdef, norm_div]
        _ ≤ ‖twistL g Δ w‖ := div_le_self (norm_nonneg _) hn
        _ ≤ B * Real.exp (B * (1 + |w.im|) ^ 2) := hB w hwa hwb hw1
        _ ≤ B * Real.exp (2 * B * Real.exp (1 * |w.im|)) := by
          apply mul_le_mul_of_nonneg_left _ hB0
          apply Real.exp_le_exp.mpr
          rw [one_mul]
          nlinarith [one_add_sq_le_two_exp (abs_nonneg w.im)]
    · intro w hw
      have hw' : w = ((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im w]
        rw [hw]
      have hc := hCc (1 / 2) w.im (by norm_num) (by norm_num)
      rw [← hw'] at hc
      norm_num at hc
      have hwa : 1 / 2 ≤ w.re := by rw [hw]
      have hd := hz1' w hwa
      have hpos : 0 < 1 + |w.im| := by positivity
      rw [hGdef, norm_div, norm_pow, div_le_iff₀ (by nlinarith)]
      calc ‖twistL g Δ w‖ ≤ max Cc 0 * (1 + |w.im|) :=
            hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
        _ ≤ 4 * max Cc 0 * ((1 + |w.im|) / 2) ^ 2 := by
            have h0 : 0 ≤ max Cc 0 := le_max_right _ _
            have h1 : (1 + |w.im|) ≤ (1 + |w.im|) ^ 2 := by nlinarith [abs_nonneg w.im]
            calc max Cc 0 * (1 + |w.im|) ≤ max Cc 0 * (1 + |w.im|) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1 h0
              _ = _ := by ring
        _ ≤ C₀ * ‖w + 1‖ ^ 2 := by
            apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)
              (by positivity)
            rw [hC₀]
            linarith [sq_nonneg ‖riemannZeta ((3 : ℝ) : ℂ)‖]
    · intro w hw
      have hw3 : 1 < w.re := by rw [hw]; norm_num
      have he := norm_unitaryL_le_zeta_sq hRP (primitiveTwist g Δ) hw3
      rw [hw] at he
      have hn : 1 ≤ ‖(w + 1) ^ 2‖ := by
        rw [norm_pow]
        have := hz1 w (by rw [hw]; norm_num)
        nlinarith
      calc ‖G w‖ = ‖twistL g Δ w‖ / ‖(w + 1) ^ 2‖ := by rw [hGdef, norm_div]
        _ ≤ ‖twistL g Δ w‖ := div_le_self (norm_nonneg _) hn
        _ ≤ ‖riemannZeta ((3 : ℝ) : ℂ)‖ ^ 2 := he
        _ ≤ C₀ := by rw [hC₀]; linarith [le_max_right Cc 0]
  refine ⟨16 * C₀, by positivity, ?_⟩
  intro z hza hzb
  have hG := hPL z hza hzb
  have hz0 : (z + 1) ^ 2 ≠ 0 := by
    apply pow_ne_zero; intro h; have := hz1 z hza; rw [h, norm_zero] at this; linarith
  have htw : twistL g Δ z = G z * (z + 1) ^ 2 := by
    rw [hGdef]; simp only; rw [div_mul_cancel₀ _ hz0]
  have hn : ‖z + 1‖ ≤ 4 * (1 + |z.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (z + 1)
    simp at this
    have : |z.re + 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_nonneg z.im]
  rw [htw, norm_mul, norm_pow]
  calc ‖G z‖ * ‖z + 1‖ ^ 2 ≤ C₀ * (4 * (1 + |z.im|)) ^ 2 :=
        mul_le_mul hG (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
          ((norm_nonneg _).trans hG)
    _ = 16 * C₀ * (1 + |z.im|) ^ 2 := by ring


end AnalyticRankExpDecay

end
