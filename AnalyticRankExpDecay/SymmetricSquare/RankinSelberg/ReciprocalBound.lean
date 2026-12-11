module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.EulerProduct

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

import PrimeNumberTheoremAnd.StrongPNT

import AnalyticRankExpDecay.NumberTheory.Zeta.Inverse
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ExceptionalZero

/-!
# The reciprocal bound for `ζ(s) L(s, sym² g)`

For a parameter system `Φ` with `IsFormParameterSystem Φ` and `SymSquareBase Φ`, and with
`RamanujanPetersson.norm_satake_le_one`, there is `b > 0` such that for `|t| ≥ 1` and
`σ ≥ 1 - b / log(3 + |t|)`, `F(σ+it) = ζ(σ+it) L(σ+it, sym² g) ≠ 0` and
`|1/F(σ+it)| ≪ log(3 + |t|)`.

The proof is that of Titchmarsh, Theorem 3.11 (as in `NumberTheory/Zeta/Inverse` for `ζ`), with
`η = b₀/(2 log(3+|t|))` and `b₀` the constant of `RankinSelberg.rankin_zero_region`:

* the zeros near height `t` (all non-real, since `|t| ≥ 1`) satisfy `Re ρ ≤ 1 - η`;
* `F'/F(σ+it) ≪ log(3+|t|)` for `1 - η/3 ≤ σ ≤ 1 + η` (`exists_norm_logDeriv_rankinOf_le`): the
  local partial fractions at `z` and at `s₁ = 1 + η + it`, the gap `|z - ρ| ≥ 2η/3`, and
  `|F'/F(s₁)| ≤ 10(-ζ'/ζ)(1+η) ≪ 1/η` (`norm_logDeriv_rankinOf_le`);
* Grönwall's inequality from `1 + η` leftwards (`inv_rankin_gronwall`);
* `|1/F(σ+it)| ≪ 1/(σ - 1)` for `1 < σ ≤ 2` (`exists_norm_inv_rankinOf_le`): by positivity with the
  weights `1 + cos θ ≥ 0`, `e^{4K u} |F(u)F(u+it)|^{-2}` is nondecreasing, and `|F(u)| ≪ 1/(u-1)`
  (the pole); the crude Euler bound `ζ(σ)⁵` would only give `(log t)⁵`.

## Main results

* `RankinSelberg.exists_ne_zero_inv_uniformBound_of_symSquareBase`: the zero-free region and the
  reciprocal bound.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., revised by D. R.
  Heath-Brown, Oxford University Press, Oxford, 1986, Theorem 3.11.
-/

@[expose] public section

open Complex Filter Topology Set

open scoped ComplexOrder

namespace AnalyticRankExpDecay.RankinSelberg

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-! ### Bounds to the right of `1` -/

/-- `‖1/F(s)‖ ≤ ‖ζ(Re s)‖⁵` for `Re s > 1`. -/
theorem rankinOf_inv_norm_le (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) : ‖(rankinOf Φ g s)⁻¹‖ ≤ ‖riemannZeta (s.re : ℂ)‖ ^ 5 := by
  rw [rankinOf, mul_inv, norm_mul, pow_succ']
  exact mul_le_mul (norm_inv_riemannZeta_le hs)
      (norm_symmetricSquareLOf_le_and_norm_inv_le hB g hs).2 (norm_nonneg _)
    (norm_nonneg _)

theorem rankinOf_shift_hasDerivAt (hB : SymSquareBase Φ) (g : HolomorphicNewform) (t : ℝ)
    {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun v : ℝ => rankinOf Φ g ((v : ℂ) + (t : ℂ) * I))
      (deriv (rankinOf Φ g) ((u : ℂ) + (t : ℂ) * I)) u := by
  have hne : (u : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hd := (rankinOf_differentiableAt hB g hne).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => rankinOf Φ g (s + (t : ℂ) * I))
      (deriv (rankinOf Φ g) ((u : ℂ) + (t : ℂ) * I)) (u : ℂ) := hd.comp_add_const _ _
  exact h2.comp_ofReal

theorem rankinOf_real_hasDerivAt (hB : SymSquareBase Φ) (g : HolomorphicNewform)
    {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun v : ℝ => rankinOf Φ g (v : ℂ)) (deriv (rankinOf Φ g) (u : ℂ)) u := by
  have hne : (u : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact (rankinOf_differentiableAt hB g hne).hasDerivAt.comp_ofReal

/-- **The `(1,1)` inequality**: `|1/F(σ + it)| ≤ C/(σ - 1)` for `1 < σ ≤ 2`. -/
theorem exists_norm_inv_rankinOf_le (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      ‖(rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ C / (σ - 1) := by
  set Kb := badConst g with hKb
  have hKb0 : 0 ≤ Kb := badConst_nonneg g
  -- `|F(u)| ≤ C₁/(u - 1)` on `(1, 2]`
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (3 / 2 : ℂ) 1).exists_bound_of_continuousOn
    (poleRemovedExt_differentiable hB g).continuous.continuousOn
  set Z := ‖riemannZeta ((2 : ℝ) : ℂ)‖ ^ 5 with hZ
  have hZpos : 0 < Z := by
    have : riemannZeta ((2 : ℝ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp)
    positivity
  refine ⟨Real.exp (4 * Kb) * (Z * Z) * (max C₁ 1), by positivity, fun σ t hσ hσ2 => ?_⟩
  have hFσ : ‖rankinOf Φ g (σ : ℂ)‖ ≤ max C₁ 1 / (σ - 1) := by
    have hne : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hmem : (σ : ℂ) ∈ Metric.closedBall (3 / 2 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have e : (σ : ℂ) - 3 / 2 = ((σ - 3 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h := hC₁ _ hmem
    rw [poleRemovedExt_of_ne g hne, norm_mul] at h
    have e : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [e] at h
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact h.trans (le_max_left _ _)
  have hFne : ∀ u : ℝ, 1 < u → ∀ τ : ℝ, rankinOf Φ g ((u : ℂ) + (τ : ℂ) * I) ≠ 0 := by
    intro u hu τ
    exact rankinOf_ne_zero hB g (by simpa using hu)
  have hFne0 : ∀ u : ℝ, 1 < u → rankinOf Φ g (u : ℂ) ≠ 0 := by
    intro u hu
    exact rankinOf_ne_zero hB g (by simpa using hu)
  -- the monotone function
  set G : ℝ → ℂ := fun u => (rankinOf Φ g (u : ℂ) * rankinOf Φ g ((u : ℂ) + (t : ℂ) * I))⁻¹
    with hG
  set A : ℝ → ℂ := fun u => logDeriv (rankinOf Φ g) (u : ℂ) +
    logDeriv (rankinOf Φ g) ((u : ℂ) + (t : ℂ) * I) with hA
  have hGd : ∀ u : ℝ, 1 < u → HasDerivAt G (-(A u) * G u) u := by
    intro u hu
    have h1 := rankinOf_real_hasDerivAt hB g hu
    have h2 := rankinOf_shift_hasDerivAt hB g t hu
    have hp : HasDerivAt (fun v : ℝ => (rankinOf Φ g (v : ℂ) *
        rankinOf Φ g ((v : ℂ) + (t : ℂ) * I))⁻¹)
        (-(deriv (rankinOf Φ g) (u : ℂ) * rankinOf Φ g ((u : ℂ) + (t : ℂ) * I) +
          rankinOf Φ g (u : ℂ) * deriv (rankinOf Φ g) ((u : ℂ) + (t : ℂ) * I)) /
          (rankinOf Φ g (u : ℂ) * rankinOf Φ g ((u : ℂ) + (t : ℂ) * I)) ^ 2) u :=
      (h1.mul h2).inv (mul_ne_zero (hFne0 u hu) (hFne u hu t))
    convert hp using 1
    simp only [hA, hG, logDeriv_apply]
    have ha := hFne0 u hu
    have hb := hFne u hu t
    generalize rankinOf Φ g (u : ℂ) = a at ha ⊢
    generalize rankinOf Φ g ((u : ℂ) + (t : ℂ) * I) = b at hb ⊢
    generalize deriv (rankinOf Φ g) (u : ℂ) = a'
    generalize deriv (rankinOf Φ g) ((u : ℂ) + (t : ℂ) * I) = b'
    field_simp
  have hAre : ∀ u : ℝ, 1 < u → (A u).re ≤ 2 * Kb := by
    intro u hu
    have hw : TrigNonneg ![(1 : ℝ), 1] ![0, t] := by
      intro θ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, Real.cos_zero]
      linarith [Real.neg_one_le_cos (t * θ)]
    have h := re_weighted_logDeriv_le hΦ hB hRP g _ _ hw hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero, abs_one] at h
    simp only [hA]
    rw [Complex.add_re] at h ⊢
    linarith
  set φ : ℝ → ℝ := fun u => Real.exp (4 * Kb * u) * ‖G u‖ ^ 2 with hφ
  have hφd : ∀ u : ℝ, 1 < u → HasDerivAt φ
      (Real.exp (4 * Kb * u) * (4 * Kb) * ‖G u‖ ^ 2 +
        Real.exp (4 * Kb * u) * (2 * inner ℝ (G u) (-(A u) * G u))) u := by
    intro u hu
    have he : HasDerivAt (fun x : ℝ => Real.exp (4 * Kb * x)) (Real.exp (4 * Kb * u) * (4 * Kb))
        u := by
      simpa using ((hasDerivAt_id u).const_mul (4 * Kb)).exp
    have hn := (hGd u hu).norm_sq
    exact he.mul hn
  have hinner : ∀ u : ℝ, inner ℝ (G u) (-(A u) * G u) = -(A u).re * ‖G u‖ ^ 2 := by
    intro u
    rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.re_mul_ofReal, neg_mul, Complex.neg_re, neg_mul]
  have hmono : MonotoneOn φ (Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
    · exact fun u hu => (hφd u hu).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun u hu => (hφd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro u hu
      rw [(hφd u hu).deriv, hinner]
      have h1 := hAre u hu
      have h0 : 0 ≤ ‖G u‖ ^ 2 := by positivity
      have hexp := Real.exp_pos (4 * Kb * u)
      have key : 0 ≤ Real.exp (4 * Kb * u) * ‖G u‖ ^ 2 * (4 * Kb - 2 * (A u).re) :=
        mul_nonneg (mul_nonneg hexp.le h0) (by linarith)
      have e : Real.exp (4 * Kb * u) * (4 * Kb) * ‖G u‖ ^ 2 +
          Real.exp (4 * Kb * u) * (2 * (-(A u).re * ‖G u‖ ^ 2)) =
          Real.exp (4 * Kb * u) * ‖G u‖ ^ 2 * (4 * Kb - 2 * (A u).re) := by ring
      rw [e]; exact key
  have hle := hmono hσ (show (2 : ℝ) ∈ Ioi 1 by norm_num) hσ2
  simp only [hφ] at hle
  -- `‖G 2‖ ≤ Z²`
  have hG2 : ‖G 2‖ ≤ Z * Z := by
    simp only [hG, mul_inv, norm_mul]
    have h1 := rankinOf_inv_norm_le hB g (s := ((2 : ℝ) : ℂ)) (by simp)
    have h2 := rankinOf_inv_norm_le hB g (s := ((2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      mul_one, add_zero] at h1 h2
    exact mul_le_mul h1 h2 (norm_nonneg _) hZpos.le
  have hGσ : ‖G σ‖ ≤ Real.exp (4 * Kb) * (Z * Z) := by
    have h4 : ‖G σ‖ ^ 2 ≤ Real.exp (4 * Kb * 2) * ‖G 2‖ ^ 2 := by
      have h1 : 1 ≤ Real.exp (4 * Kb * σ) := Real.one_le_exp (by positivity)
      nlinarith [sq_nonneg ‖G σ‖]
    have h5 : ‖G σ‖ ^ 2 ≤ (Real.exp (4 * Kb) * ‖G 2‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      convert h4 using 3
      ring
    have h6 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h5
    exact h6.trans (mul_le_mul_of_nonneg_left hG2 (Real.exp_pos _).le)
  -- conclusion
  have heq : (rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹ = G σ * rankinOf Φ g (σ : ℂ) := by
    simp only [hG]
    have := hFne0 σ hσ
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ this, one_mul]
  rw [heq, norm_mul]
  calc ‖G σ‖ * ‖rankinOf Φ g (σ : ℂ)‖
      ≤ (Real.exp (4 * Kb) * (Z * Z)) * (max C₁ 1 / (σ - 1)) :=
        mul_le_mul hGσ hFσ (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### The strip `1 - η/3 ≤ σ ≤ 1 + η` -/

/-- The width `η_t = b₀/(2 log(3+|t|))`. -/
noncomputable def etaW (b₀ t : ℝ) : ℝ := b₀ / (2 * Real.log (3 + |t|))

theorem etaW_pos {b₀ : ℝ} (hb : 0 < b₀) (t : ℝ) : 0 < etaW b₀ t := by
  have := one_le_logT t; unfold etaW; positivity

theorem etaW_le {b₀ : ℝ} (hb' : b₀ ≤ 1 / 2000) (t : ℝ) : etaW b₀ t ≤ 1 / 4000 := by
  have hL := one_le_logT t
  unfold etaW
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem log_im_le_two_log {t y : ℝ} (ht : 1 ≤ |t|) (hy : |y - t| ≤ 3 / 4) :
    Real.log (3 + |y|) ≤ 2 * Real.log (3 + |t|) := by
  have h := Real.log_pow (3 + |t|) 2
  push_cast at h
  rw [← h]
  refine Real.log_le_log (by positivity) ?_
  have : |y| ≤ |t| + 3 / 4 := by
    have := abs_sub_abs_le_abs_sub y t
    linarith
  nlinarith [abs_nonneg t]

/-- `F'/F(σ+it) ≪ log(3+|t|)` on `1 - η/3 ≤ σ ≤ 1 + η`, `|t| ≥ 1`, and `F ≠ 0` there. -/
theorem exists_norm_logDeriv_rankinOf_le (hB : SymSquareBase Φ) (g : HolomorphicNewform) {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb₀' : b₀ ≤ 1 / 2000)
    (hzr : ∀ ρ : ℂ, rankinOf Φ g ρ = 0 → 1 - b₀ / Real.log (3 + |ρ.im|) ≤ ρ.re →
      ρ.im = 0 ∧ ρ.re < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ |t| → ∀ σ : ℝ, 1 - etaW b₀ t / 3 ≤ σ →
      σ ≤ 1 + etaW b₀ t →
      rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      ‖logDeriv (rankinOf Φ g) ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * Real.log (3 + |t|) := by
  obtain ⟨Kl, hKl, W, hP⟩ := exists_localPF hB g
  obtain ⟨A, hA1, hSZ⟩ := ShiftZeroBound
  refine ⟨100 / b₀ + 50 * A + 6 * Kl + 6, by positivity, fun t ht σ hσ1 hσ2 => ?_⟩
  set L := Real.log (3 + |t|) with hL
  have hL1 : 1 ≤ L := one_le_logT t
  set η := etaW b₀ t with hη
  have hηpos : 0 < η := etaW_pos hb₀ t
  have hηle : η ≤ 1 / 4000 := etaW_le hb₀' t
  have hηL : 1 / η = 2 * L / b₀ := by rw [hη, etaW, hL]; field_simp
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with hz
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I with hs₁
  have hzre : z.re = σ := by simp [hz]
  have hzim : z.im = t := by simp [hz]
  have hs₁re : s₁.re = 1 + η := by simp [hs₁]
  have hs₁im : s₁.im = t := by simp [hs₁]
  -- nonvanishing in the strip
  have hFz : ∀ w : ℂ, w.im = t → 1 - η / 3 ≤ w.re → rankinOf Φ g w ≠ 0 := by
    intro w hw hwre h0
    have hreg : 1 - b₀ / Real.log (3 + |w.im|) ≤ w.re := by
      rw [hw, ← hL]
      have : η / 3 ≤ b₀ / L := by
        rw [hη, etaW, ← hL, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have := (hzr w h0 hreg).1
    rw [hw] at this
    rw [this, abs_zero] at ht
    norm_num at ht
  have hF1 := hFz z hzim (by rw [hzre]; exact hσ1)
  refine ⟨hF1, ?_⟩
  have hFs₁ := hFz s₁ hs₁im (by rw [hs₁re]; linarith)
  have hne1 : ∀ w : ℂ, w.im = t → w ≠ 1 := by
    intro w hw h; rw [h, one_im] at hw; rw [← hw, abs_zero] at ht; norm_num at ht
  have hz1 := hne1 z hzim
  have hs₁1 := hne1 s₁ hs₁im
  -- the window bounds
  have hwin : ∀ w : ℂ, w.im = t → 1 - η / 3 ≤ w.re → w.re ≤ 1 + η → ‖w - stripCenter t‖ ≤ 2 /
      3 := by
    intro w hw h1 h2
    have e : w - stripCenter t = ((w.re - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [stripCenter, hw]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hEz := hP.bound t z (hwin z hzim (by rw [hzre]; exact hσ1) (by rw [hzre]; exact hσ2))
    (fun h => hF1 ((poleRemovedExt_eq_zero_iff g hz1).mp h))
  have hEs := hP.bound t s₁ (hwin s₁ hs₁im (by rw [hs₁re]; linarith) (by rw [hs₁re]))
    (fun h => hFs₁ ((poleRemovedExt_eq_zero_iff g hs₁1).mp h))
  rw [← hL] at hEz hEs
  -- `‖1/(w - 1)‖ ≤ 1`
  have hpole : ∀ w : ℂ, w.im = t → ‖1 / (w - 1)‖ ≤ 1 := by
    intro w hw
    rw [norm_div, norm_one]
    have : 1 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      rw [sub_im, one_im, sub_zero, hw] at this
      linarith
    exact (div_le_one (by linarith)).mpr this
  -- the zeros in the window lie to the left of `1 - η`
  have hzero : ∀ ρ ∈ W t, ρ.re < 1 - η := by
    intro ρ hρ
    obtain ⟨hHρ, hρc⟩ := hP.mem t ρ hρ
    have hFρ := (poleRemovedExt_zero_facts hB g hHρ).2
    have hy : |ρ.im - t| ≤ 3 / 4 := by
      have := Complex.abs_im_le_norm (ρ - stripCenter t)
      rw [sub_im, stripCenter_im] at this
      linarith
    have hρim : ρ.im ≠ 0 := by
      intro h; rw [h, zero_sub, abs_neg] at hy; linarith
    have hout : ρ.re < 1 - b₀ / Real.log (3 + |ρ.im|) := by
      by_contra hc
      exact hρim (hzr ρ hFρ (not_lt.mp hc)).1
    have hLρ := log_im_le_two_log ht hy
    have hLρ1 := one_le_logT ρ.im
    have : η ≤ b₀ / Real.log (3 + |ρ.im|) := by
      rw [hη, etaW, ← hL, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- comparison of the partial-fraction sums
  have hs₁z : ‖s₁ - z‖ ≤ 4 * η / 3 := by
    have e : s₁ - z = ((1 + η - σ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs₁, hz]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hterm : ∀ ρ ∈ W t, ‖(analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ) -
      (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (s₁ - ρ)‖ ≤
      4 * ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (s₁ - ρ)).re := by
    intro ρ hρ
    set m : ℝ := (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmC : (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) = (m : ℂ) := by simp [hm]
    rw [hmC]
    set a := z - ρ with ha
    set b := s₁ - ρ with hb
    have hρre := hzero ρ hρ
    have hare : 2 * η / 3 ≤ a.re := by
      simp only [ha, sub_re, hzre]; linarith
    have hapos : 2 * η / 3 ≤ ‖a‖ := hare.trans (Complex.re_le_norm a)
    have hbre : η ≤ b.re := by
      simp only [hb, sub_re, hs₁re]; linarith
    have hbn : b.re ≤ ‖b‖ := Complex.re_le_norm b
    have ha0 : 0 < ‖a‖ := by linarith
    have hb0 : 0 < ‖b‖ := by linarith
    have hba : b - a = s₁ - z := by rw [ha, hb]; ring
    have hbnorm : ‖b‖ ≤ 3 * ‖a‖ := by
      have : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa using norm_add_le (b - a) a
      rw [hba] at this
      linarith
    have ha0' : a ≠ 0 := norm_pos_iff.mp ha0
    have hb0' : b ≠ 0 := norm_pos_iff.mp hb0
    have e : (m : ℂ) / a - (m : ℂ) / b = (m : ℂ) * (b - a) / (a * b) := by
      field_simp
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0,
      hba]
    have hre_eq : ((m : ℂ) / b).re = m * b.re / ‖b‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      simp
    rw [hre_eq, div_le_iff₀ (by positivity)]
    have key : m * ‖s₁ - z‖ * ‖b‖ ≤ 4 * m * η * ‖a‖ := by
      have h1' : m * ‖s₁ - z‖ ≤ m * (4 * η / 3) := mul_le_mul_of_nonneg_left hs₁z hm0
      have h2' : m * ‖s₁ - z‖ * ‖b‖ ≤ m * (4 * η / 3) * (3 * ‖a‖) :=
        mul_le_mul h1' hbnorm hb0.le (by positivity)
      linarith
    have : 4 * (m * b.re / ‖b‖ ^ 2) * (‖a‖ * ‖b‖) = 4 * m * b.re * ‖a‖ / ‖b‖ := by
      field_simp
    rw [this, le_div_iff₀ hb0]
    have : 4 * m * η * ‖a‖ ≤ 4 * m * b.re * ‖a‖ := by
      have := mul_le_mul_of_nonneg_left hbre (by positivity : 0 ≤ 4 * m)
      nlinarith
    nlinarith
  set S : ℂ → ℂ := zsum Φ g (W t) with hSdef
  have hdiff : ‖S z - S s₁‖ ≤ 4 * (S s₁).re := by
    have e : S z - S s₁ = ∑ ρ ∈ W t, ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ) -
        (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (s₁ - ρ)) := by
      simp only [hSdef, zsum, Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    simp only [hSdef, zsum, Complex.re_sum, Finset.mul_sum]
  -- the bound at `s₁`
  have hLs₁ : ‖logDeriv (rankinOf Φ g) s₁‖ ≤ 10 * (1 / η + A) := by
    have h := norm_logDeriv_rankinOf_le hB g (s := s₁) (by rw [hs₁re]; linarith)
    rw [hs₁re] at h
    have h2 := hSZ η ⟨hηpos, by linarith⟩
    push_cast at h
    linarith
  have hHs₁ : logDeriv (poleRemovedExt Φ g) s₁ = 1 / (s₁ - 1) + logDeriv (rankinOf Φ g) s₁ :=
    logDeriv_poleRemovedExt hB g hs₁1 hFs₁
  have hHz : logDeriv (poleRemovedExt Φ g) z = 1 / (z - 1) + logDeriv (rankinOf Φ g) z :=
    logDeriv_poleRemovedExt hB g hz1 hF1
  have hSs₁ : ‖S s₁‖ ≤ 10 * (1 / η + A) + 1 + Kl * L := by
    have h1 : ‖S s₁‖ ≤ ‖S s₁ - logDeriv (poleRemovedExt Φ g) s₁‖ + ‖logDeriv (poleRemovedExt Φ g)
        s₁‖ := by
      simpa using norm_add_le (S s₁ - logDeriv (poleRemovedExt Φ g) s₁)
          (logDeriv (poleRemovedExt Φ g) s₁)
    rw [norm_sub_rev] at h1
    have h2 : ‖logDeriv (poleRemovedExt Φ g) s₁‖ ≤ 1 + 10 * (1 / η + A) := by
      rw [hHs₁]
      exact (norm_add_le _ _).trans (add_le_add (hpole s₁ hs₁im) hLs₁)
    linarith
  have hLz : ‖logDeriv (rankinOf Φ g) z‖ ≤ 5 * ‖S s₁‖ + Kl * L + 1 := by
    have e : logDeriv (rankinOf Φ g) z = (logDeriv (poleRemovedExt Φ g) z - S z) + (S z - S s₁) + S
        s₁ -
        1 / (z - 1) := by rw [hHz]; ring
    rw [e]
    have h4 := (Complex.re_le_norm (S s₁))
    calc _ ≤ ‖(logDeriv (poleRemovedExt Φ g) z - S z) + (S z - S s₁) + S s₁‖ + ‖1 / (z - 1)‖ :=
          norm_sub_le _ _
      _ ≤ (‖logDeriv (poleRemovedExt Φ g) z - S z‖ + ‖S z - S s₁‖ + ‖S s₁‖) + 1 := by
          gcongr
          · exact norm_add₃_le
          · exact hpole z hzim
      _ ≤ 5 * ‖S s₁‖ + Kl * L + 1 := by linarith
  rw [hηL] at hSs₁
  have hb2 : 2 * L / b₀ = (2 / b₀) * L := by ring
  rw [hb2] at hSs₁
  have hAL : A ≤ A * L := le_mul_of_one_le_right (by linarith) hL1
  calc ‖logDeriv (rankinOf Φ g) z‖ ≤ 5 * ‖S s₁‖ + Kl * L + 1 := hLz
    _ ≤ 5 * (10 * (2 / b₀ * L + A) + 1 + Kl * L) + Kl * L + 1 := by linarith
    _ = 100 / b₀ * L + 50 * A + 6 * (Kl * L) + 6 := by ring
    _ ≤ 100 / b₀ * L + 50 * (A * L) + 6 * (Kl * L) + 6 * L := by linarith
    _ = (100 / b₀ + 50 * A + 6 * Kl + 6) * L := by ring

/-! ### Grönwall and the theorem -/

/-- Grönwall's inequality, as for `ζ`: integrating `F'/F ≪ log(3+|t|)` leftwards from `1 + η`. -/
theorem inv_rankin_gronwall (hB : SymSquareBase Φ) (g : HolomorphicNewform) {b₀ K : ℝ}
    (hLD : ∀ t : ℝ, 1 ≤ |t| → ∀ σ : ℝ, 1 - etaW b₀ t / 3 ≤ σ → σ ≤ 1 + etaW b₀ t →
      rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      ‖logDeriv (rankinOf Φ g) ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * Real.log (3 + |t|))
    {t : ℝ} (ht : 1 ≤ |t|) {σ : ℝ} (hσ : 1 - etaW b₀ t / 3 ≤ σ) (hσ' : σ ≤ 1 + etaW b₀ t) :
    ‖(rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      ‖(rankinOf Φ g (((1 + etaW b₀ t : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ *
        Real.exp (K * Real.log (3 + |t|) * (1 + etaW b₀ t - σ)) := by
  set η := etaW b₀ t with hη
  set w : ℝ → ℂ := fun v => ((1 + η - v : ℝ) : ℂ) + (t : ℂ) * I with hw
  have hwre : ∀ v, (w v).re = 1 + η - v := by intro v; simp [hw]
  have hwim : ∀ v, (w v).im = t := by intro v; simp [hw]
  set b := 1 + η - σ with hb
  have hb0 : 0 ≤ b := by linarith
  have hwin : ∀ v ∈ Set.Icc 0 b, 1 - η / 3 ≤ 1 + η - v ∧ 1 + η - v ≤ 1 + η := by
    intro v hv; constructor <;> linarith [hv.1, hv.2]
  have hwv : ∀ v, w v = ((1 + η - v : ℝ) : ℂ) + (t : ℂ) * I := fun v => rfl
  have hne : ∀ v ∈ Set.Icc 0 b, rankinOf Φ g (w v) ≠ 0 := by
    intro v hv
    rw [hwv]
    exact (hLD t ht (1 + η - v) (hwin v hv).1 (hwin v hv).2).1
  have hne1 : ∀ v, w v ≠ 1 := by
    intro v h
    have := congrArg Complex.im h
    rw [hwim, Complex.one_im] at this
    rw [this, abs_zero] at ht; norm_num at ht
  set f : ℝ → ℂ := fun v => (rankinOf Φ g (w v))⁻¹ with hf
  set f' : ℝ → ℂ := fun v => -(deriv (rankinOf Φ g) (w v) * (-1 : ℂ)) /
    (rankinOf Φ g (w v)) ^ 2 with hf'
  have hderiv : ∀ v ∈ Set.Icc 0 b, HasDerivAt f (f' v) v := by
    intro v hv
    have hw' : HasDerivAt w (-1 : ℂ) v := by
      have h1 : HasDerivAt (fun x : ℝ => (1 + η - x : ℝ)) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 + η)
      have h2 := h1.ofReal_comp
      simpa [hw] using h2.add_const ((t : ℂ) * I)
    have hz : HasDerivAt (rankinOf Φ g) (deriv (rankinOf Φ g) (w v)) (w v) :=
      (rankinOf_differentiableAt hB g (hne1 v)).hasDerivAt
    have hc := hz.comp v hw'
    exact hc.inv (hne v hv)
  have hcont : ContinuousOn f (Set.Icc 0 b) := fun v hv =>
    (hderiv v hv).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ Set.Ico 0 b, ‖f' v‖ ≤ (K * Real.log (3 + |t|)) * ‖f v‖ + 0 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 b := Set.Ico_subset_Icc_self hv
    have e : f' v = (logDeriv (rankinOf Φ g) (w v)) * f v := by
      simp only [hf', hf, logDeriv_apply]
      field_simp [hne v hv']
    rw [e, norm_mul, add_zero]
    have := (hLD t ht (1 + η - v) (hwin v hv').1 (hwin v hv').2).2
    rw [← hwv] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun v hv => (hderiv v (Set.Ico_subset_Icc_self hv)).hasDerivWithinAt) le_rfl hbound
    b ⟨hb0, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hg
  have e1 : f b = (rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹ := by
    simp only [hf, hw, hb]; congr 3; push_cast; ring
  have e0 : f 0 = (rankinOf Φ g (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹ := by
    simp [hf, hw]
  rw [e1, e0] at hg
  linarith [hg]

/-- **The zero-free region for an arbitrary parameter system**: the zero-free region at height
`|t| ≥ 1`
and `|1/(ζ(s) L(s, sym² g))| ≪ log(3+|t|)` there, from `IsFormParameterSystem Φ`, the components
`localReal`, `localRoots`, `entire`, `convexity`, `rankinPole` of `SymSquareBase Φ`, and
`RamanujanPetersson.norm_satake_le_one`. -/
theorem exists_ne_zero_inv_uniformBound_of_symSquareBase (hΦ : IsFormParameterSystem Φ)
    (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) :
    ∀ g : HolomorphicNewform, ∃ b : ℝ, 0 < b ∧
      (∀ σ t : ℝ, 1 ≤ |t| → 1 - b / Real.log (3 + |t|) ≤ σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
          symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      UniformBound {z : ℝ × ℝ | 1 ≤ |z.2| ∧ 1 - b / Real.log (3 + |z.2|) ≤ z.1}
        (fun z : ℝ × ℝ => (riemannZeta ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) *
          symmetricSquareLOf Φ g ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹)
        (fun z : ℝ × ℝ => Real.log (3 + |z.2|)) := by
  intro g
  obtain ⟨b₀, hb₀, hb₀', hzr, -⟩ := rankin_zero_region hΦ hB hRP g
  obtain ⟨K, hK, hstrip⟩ := exists_norm_logDeriv_rankinOf_le hB g hb₀ hb₀' hzr
  obtain ⟨C₁, hC₁, h11⟩ := exists_norm_inv_rankinOf_le hΦ hB hRP g
  have hreg : ∀ t : ℝ, b₀ / 6 / Real.log (3 + |t|) = etaW b₀ t / 3 := by
    intro t; unfold etaW; field_simp; ring
  set Z := ‖riemannZeta ((2 : ℝ) : ℂ)‖ ^ 5 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set C := 2 * C₁ / b₀ * Real.exp (2 * K * b₀ / 3) + Z with hC
  have hexp1 : 1 ≤ Real.exp (2 * K * b₀ / 3) := Real.one_le_exp (by positivity)
  refine ⟨b₀ / 6, by positivity, ?_, ⟨C, by positivity, ?_⟩⟩
  · intro σ t ht hσ
    rw [hreg] at hσ
    change rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I) ≠ 0
    rcases le_or_gt σ (1 + etaW b₀ t) with h | h
    · exact (hstrip t ht σ hσ h).1
    · exact rankinOf_ne_zero hB g (by simp; linarith [etaW_pos hb₀ t])
  · rintro ⟨σ, t⟩ ⟨ht, hσ⟩
    simp only at ht hσ ⊢
    rw [hreg] at hσ
    change ‖(rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ C * Real.log (3 + |t|)
    set L := Real.log (3 + |t|) with hL
    have hL1 : 1 ≤ L := one_le_logT t
    set η := etaW b₀ t with hη
    have hηpos : 0 < η := etaW_pos hb₀ t
    have hηle : η ≤ 1 / 4000 := etaW_le hb₀' t
    have hηL : C₁ / η = 2 * C₁ / b₀ * L := by rw [hη, etaW, ← hL]; field_simp
    have hC₁η : C₁ / η ≤ C * L := by
      rw [hηL]
      have : 2 * C₁ / b₀ * L ≤ 2 * C₁ / b₀ * Real.exp (2 * K * b₀ / 3) * L := by
        have h0 : 0 ≤ 2 * C₁ / b₀ * L := by positivity
        nlinarith
      have : 2 * C₁ / b₀ * Real.exp (2 * K * b₀ / 3) * L ≤ C * L := by
        rw [hC]; nlinarith
      linarith
    rcases le_or_gt σ (1 + η) with h1 | h1
    · -- Grönwall from `1 + η`
      have hg := inv_rankin_gronwall hB g hstrip ht hσ h1
      rw [← hη, ← hL] at hg
      have hA := h11 (1 + η) t (by linarith) (by linarith)
      rw [show 1 + η - 1 = η by ring] at hA
      have hexp : Real.exp (K * L * (1 + η - σ)) ≤ Real.exp (2 * K * b₀ / 3) := by
        apply Real.exp_le_exp.mpr
        have h1' : K * L * (1 + η - σ) ≤ K * L * (4 / 3 * η) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2' : K * L * (4 / 3 * η) = 2 * K * b₀ / 3 := by
          rw [hη, etaW, ← hL]; field_simp; ring
        linarith
      calc ‖(rankinOf Φ g ((σ : ℂ) + (t : ℂ) * I))⁻¹‖
          ≤ ‖(rankinOf Φ g (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ *
              Real.exp (K * L * (1 + η - σ)) := hg
        _ ≤ (C₁ / η) * Real.exp (2 * K * b₀ / 3) :=
            mul_le_mul hA hexp (by positivity) (by positivity)
        _ = 2 * C₁ / b₀ * Real.exp (2 * K * b₀ / 3) * L := by rw [hηL]; ring
        _ ≤ C * L := by
            rw [hC]; nlinarith
    · rcases le_or_gt σ 2 with h2 | h2
      · have hA := h11 σ t (by linarith) h2
        have : C₁ / (σ - 1) ≤ C₁ / η :=
          div_le_div_of_nonneg_left hC₁.le hηpos (by linarith)
        linarith
      · have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith
        have h := rankinOf_inv_norm_le hB g hre
        have e : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
        rw [e] at h
        have hmono : ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta ((2 : ℝ) : ℂ)‖ :=
          (norm_zeta_strict_mono_ofReal (by norm_num) h2).le
        have h5 : ‖riemannZeta (σ : ℂ)‖ ^ 5 ≤ Z := pow_le_pow_left₀ (norm_nonneg _) hmono 5
        have : Z ≤ C * L := by
          have : Z ≤ C := by
            rw [hC]; have : 0 ≤ 2 * C₁ / b₀ * Real.exp (2 * K * b₀ / 3) := by positivity
            linarith
          nlinarith
        linarith

end AnalyticRankExpDecay.RankinSelberg

end
