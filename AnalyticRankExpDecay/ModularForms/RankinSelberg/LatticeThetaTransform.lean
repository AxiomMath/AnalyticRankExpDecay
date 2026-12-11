/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/ModularForms/RankinSelbergContinuation.lean`.
-/

module

public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

public import AnalyticRankExpDecay.ModularForms.JacobiTheta.LatticeTheta

import Mathlib.NumberTheory.LSeries.SumCoeff

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma

/-!
# Coset-integrated lattice theta transforms

For a cusp form `f ∈ S_k(Γ₁(N))` this file sets up the two analytic ingredients of the
Rankin–Selberg continuation of `RankinSelberg/Continuation.lean`. First, the mean-square coefficient
series `∑ ‖a_n(f)‖² n^{-w}` converges absolutely on `Re w > k`, by Hecke's Parseval bound for the
partial sums of `‖a_n(f)‖²`. Second, for `M ≥ 1` the integral of `|f(τ)|² (Im τ)^k θ(t; Mτ)` over a
`Γ₀(N)`-coset tiling of the fundamental domain (`scaledLatticeThetaIntegral`) is finite and
continuous in `t`; this rests on uniform exponential decay of the Petersson density at the cusp and
on a bound for `θ(t; z) - 1` on the fundamental domain through `ϑ₃`.

## Main results

* `normSqCoeffLSeries`, `LSeriesSummable_norm_sq_qExpansion_coeff`,
  `abscissaOfAbsConv_norm_sq_qExpansion_coeff_le`, `differentiableAt_normSqCoeffLSeries`: the
  mean-square series and its convergence on `Re w > k`.
* `gamma0PeterssonSelf`: the Petersson self-integral of `f` over the `Γ₀(N)`-coset tiling.
* `scaledLatticeThetaIntegral`, `integrableOn_coset_theta_fd`,
  `scaledLatticeThetaIntegral_sub_eq_sum_setIntegral`, `continuousOn_scaledLatticeThetaIntegral`:
  the coset-integrated theta transform, its integrability and continuity.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I, II*, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup ModularForm

open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace AnalyticRankExpDecay.ThetaRankinSelberg

/-! ### The mean-square coefficient series -/

/-- The shifted squared-norm Fourier-coefficient Dirichlet series
$\sum_{n = 1}^{\infty} \|a_n(f)\|^2 n^{-(s + k - 1)}$ of a level-$N$, weight-$k$ cusp form $f$. -/
def normSqCoeffLSeries {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) (s + k - 1)

/-- Definitional unfolding of `ThetaRankinSelberg.normSqCoeffLSeries`. -/
theorem normSqCoeffLSeries_def {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) :
    normSqCoeffLSeries f s =
      LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) (s + k - 1) := by
  unfold normSqCoeffLSeries
  rfl

/-- Absolute summability of $\sum_{n = 1}^{\infty} \|a_n(f)\|^2 n^{-w}$ on $\mathrm{Re}(w) > k$,
proved directly from Hecke's mean-square cusp bound without Deligne's bound. -/
theorem LSeriesSummable_norm_sq_qExpansion_coeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {w : ℂ} (hw : (k : ℝ) < w.re) :
    LSeriesSummable (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) w := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le f
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hC
  have hC_nn : 0 ≤ C := by
    have h1 := hC 1
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1
  have hbigO :
      (fun n : ℕ ↦
        ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ)‖) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) := by
    refine IsBigO.of_bound (C * (2 : ℝ) ^ k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have hnorm_sum :
        ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ)‖ =
          ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hle1 :
        ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2 ≤ C * ((n + 1 : ℕ) : ℝ) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hC (n + 1))
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      have hn' : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
      linarith
    have hpow : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
      calc ((n + 1 : ℕ) : ℝ) ^ k
          ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h2n k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), hnorm_sum,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_natCast]
    calc ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2
        ≤ C * ((2 : ℝ) ^ k * (n : ℝ) ^ k) := hle1.trans (mul_le_mul_of_nonneg_left hpow hC_nn)
      _ = C * (2 : ℝ) ^ k * (n : ℝ) ^ k := by ring
  exact LSeriesSummable_of_sum_norm_bigO hbigO (Nat.cast_nonneg k) hw

/-- Abscissa bound `abscissaOfAbsConv ≤ k` for the squared-norm Fourier coefficients of $f$. -/
theorem abscissaOfAbsConv_norm_sq_qExpansion_coeff_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) ≤ ((k : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_norm_sq_qExpansion_coeff f (by simpa using hy)

/-- Complex differentiability of `normSqCoeffLSeries f` at every $s \in \mathbb{C}$ with
$1 < \mathrm{Re}(s)$. -/
theorem differentiableAt_normSqCoeffLSeries {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (normSqCoeffLSeries f) s := by
  let a : ℕ → ℂ := fun n ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)
  have hopen : IsOpen {z : ℂ | (k : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : s + (k : ℂ) - 1 ∈ {z : ℂ | (k : ℝ) < z.re} := by
    simp only [Set.mem_ofPred_eq, sub_re, add_re, natCast_re, one_re]
    linarith
  have hdiffOn : DifferentiableOn ℂ (LSeries a) {z : ℂ | (k : ℝ) < z.re} :=
    (LSeries_differentiableOn a).mono fun z hz ↦
      (abscissaOfAbsConv_norm_sq_qExpansion_coeff_le f).trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  exact (hdiffOn.differentiableAt (hopen.mem_nhds hmem)).comp s
    ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)

/-! ### The coset-integrated lattice theta transforms -/

@[expose] def posScaleH (M : ℕ) (hM : 0 < M) (w : ℍ) : ℍ :=
  ⟨(M : ℂ) * (w : ℂ), by
    simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) w.im_pos⟩

private lemma posScaleH_im (M : ℕ) (hM : 0 < M) (w : ℍ) :
    (posScaleH M hM w).im = (M : ℝ) * w.im := by
  simp [posScaleH, ← UpperHalfPlane.coe_im]

private lemma continuous_posScaleH (M : ℕ) (hM : 0 < M) :
    Continuous (posScaleH M hM) := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun w : ℍ ↦ (M : ℂ) * (w : ℂ)
  fun_prop

lemma one_half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    (1 / 2 : ℝ) ≤ τ.im := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

private lemma jacobiTheta₃_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.jacobiTheta₃ u₂ ≤ Real.jacobiTheta₃ u₁ := by
  rw [Real.jacobiTheta₃_def, Real.jacobiTheta₃_def]
  exact (Real.summable_exp_neg_pi_mul_sq_int (hu₁.trans_le hle)).tsum_le_tsum
    (fun n ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hle (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)])))
    (Real.summable_exp_neg_pi_mul_sq_int hu₁)

private lemma riemannPsi_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.riemannPsi u₂ ≤ Real.riemannPsi u₁ := by
  have h := jacobiTheta₃_anti_local hu₁ hle
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu₁,
    Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (hu₁.trans_le hle)] at h
  linarith

private lemma sqrt_mul_jacobiTheta₂Cos_zero {X : ℝ} (hX : 0 < X) :
    Real.sqrt X * Real.jacobiTheta₂Cos X 0 = Real.jacobiTheta₃ (1 / X) := by
  have h := congrArg (Real.sqrt X * ·) (Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum hX 0)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hX), one_mul] at h
  rw [h, Real.jacobiTheta₃_def]
  refine tsum_congr fun m ↦ ?_
  congr 1
  field_simp [hX.ne']
  ring

lemma jacobiTheta₃_le_mul_one_add_sqrt_inv {u : ℝ} (hu : 0 < u) :
    Real.jacobiTheta₃ u ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
  by_cases hu1 : 1 ≤ u
  · calc Real.jacobiTheta₃ u
        ≤ Real.jacobiTheta₃ 1 := jacobiTheta₃_anti_local zero_lt_one hu1
      _ ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
          have h1 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
          nlinarith [Real.sqrt_nonneg (1 / u)]
  · push Not at hu1
    have hinv1 : 1 ≤ 1 / u := (one_le_div hu).mpr hu1.le
    have htrans := Real.jacobiTheta₃_inv (one_div_pos.mpr hu)
    rw [one_div_one_div] at htrans
    rw [htrans]
    have hle := jacobiTheta₃_anti_local zero_lt_one hinv1
    have hnn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    nlinarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (1 / u))]

private lemma latticeTheta_anti_fst {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (w : ℍ) :
    Real.latticeTheta t₂ w ≤ Real.latticeTheta t₁ w := by
  rw [Real.latticeTheta_def, Real.latticeTheta_def]
  exact (Real.summable_latticeTheta_term (ht₁.trans_le hle) w).tsum_le_tsum
    (fun p ↦ Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr Real.pi_pos.le))
        (div_nonneg (sq_nonneg _) w.im_pos.le))
    (Real.summable_latticeTheta_term ht₁ w)

lemma latticeTheta_sub_one_le_of_mem_fd {t : ℝ} (ht : 0 < t) {w : ℍ} :
    Real.latticeTheta t w - 1 ≤
      2 * Real.riemannPsi (t / w.im) +
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
  have hy : 0 < w.im := w.im_pos
  have hX : 0 < w.im / t := div_pos hy ht
  have hu : 0 < t / w.im := div_pos ht hy
  have h1d : 1 / (w.im / t) = t / w.im := one_div_div w.im t
  have hfirst : Real.sqrt (w.im / t) * Real.jacobiTheta₂Cos (w.im / t) 0 =
      1 + 2 * Real.riemannPsi (t / w.im) := by
    rw [sqrt_mul_jacobiTheta₂Cos_zero hX, h1d,
      Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu]
  rw [Real.latticeTheta_eq_add_tsum_nat ht w, hfirst]
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := fun n₁ n₂ h ↦
    Nat.succ_injective (Int.ofNat.inj h)
  have htail :
      ∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) ≤
        Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im) := by
    have hsum1 : Summable fun n : ℕ ↦
        Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) :=
      ((Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos ht w).comp_injective hinj).congr
        fun n ↦ by simp
    have hsum2 : Summable fun n : ℕ ↦
        Real.jacobiTheta₃ (w.im / t) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im)) :=
      (Real.summable_exp_neg_pi_mul_sq_nat (mul_pos ht hy)).mul_left _
    rw [Real.riemannPsi_def, ← tsum_mul_left]
    refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
    have harg : -t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2 =
        -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im) := by ring
    rw [harg, mul_comm (Real.jacobiTheta₃ (w.im / t))]
    exact mul_le_mul_of_nonneg_left (Real.jacobiTheta₂Cos_le_jacobiTheta₃ hX _) (Real.exp_pos _).le
  have hinv := Real.jacobiTheta₃_inv hX
  rw [h1d] at hinv
  have hmul :
      2 * Real.sqrt (w.im / t) *
          (∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re)) ≤
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
    calc 2 * Real.sqrt (w.im / t) * _
        ≤ 2 * Real.sqrt (w.im / t) * (Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * (Real.sqrt (w.im / t) * Real.jacobiTheta₃ (w.im / t)) * Real.riemannPsi (t * w.im) :=
          by ring
      _ = 2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by rw [← hinv]
  linarith

lemma exists_im_smul_scale_le_mul_im (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ ModularGroup.fd, ∀ γ : SL(2, ℤ),
      (γ • posScaleH M hM (δ • τ)).im ≤ K * τ.im := by
  let c : ℝ := (δ 1 0 : ℝ)
  let d : ℝ := (δ 1 1 : ℝ)
  let Cδ : ℝ := 2 * c ^ 2 + 8 * d ^ 2 + 1
  have hCδ_ge1 : (1 : ℝ) ≤ Cδ := by
    dsimp only [Cδ]
    nlinarith [sq_nonneg c, sq_nonneg d]
  refine ⟨max (2 * (M : ℝ)) Cδ, hCδ_ge1.trans (le_max_right _ _), fun τ hτ γ ↦ ?_⟩
  have hy_half : (1 / 2 : ℝ) ≤ τ.im := one_half_le_im_of_mem_fd hτ
  have hy_pos : 0 < τ.im := τ.im_pos
  have hc2d2 : 1 ≤ c ^ 2 + d ^ 2 := by
    have hdet : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
    have hne : δ 1 0 ≠ 0 ∨ δ 1 1 ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at hdet
      omega
    have hint : (1 : ℤ) ≤ (δ 1 0) ^ 2 + (δ 1 1) ^ 2 := by
      rcases hne with h1 | h2
      · nlinarith [sq_nonneg (δ 1 1), Int.one_le_abs h1, sq_abs (δ 1 0)]
      · nlinarith [sq_nonneg (δ 1 0), Int.one_le_abs h2, sq_abs (δ 1 1)]
    dsimp only [c, d]
    exact_mod_cast hint
  have hden_eq : Complex.normSq (denom δ τ) =
      c ^ 2 * Complex.normSq (τ : ℂ) + 2 * c * d * τ.re + d ^ 2 := by
    have h1 : denom δ τ = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      simp [denom, c, d]
    rw [h1, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, mul_re, ofReal_re, coe_re, ofReal_im, coe_im, zero_mul, sub_zero,
      add_im, mul_im, add_zero]
    ring
  have hre_bounds : -1 / 2 ≤ τ.re ∧ τ.re ≤ 1 / 2 := by
    have habs := abs_le.mp hτ.2
    exact ⟨by linarith, habs.2⟩
  have hden_lo : 1 / 2 ≤ Complex.normSq (denom δ τ) := by
    have :
        c ^ 2 * Complex.normSq (τ : ℂ) + 2 * c * d * τ.re + d ^ 2 - (c ^ 2 + d ^ 2) / 2 =
          c ^ 2 * (Complex.normSq (τ : ℂ) - 1) +
            (1 / 2) * (1 / 2 + τ.re) * (c + d) ^ 2 +
            (1 / 2) * (1 / 2 - τ.re) * (c - d) ^ 2 := by ring
    rw [hden_eq]
    nlinarith [hτ.1, hre_bounds.1, hre_bounds.2, sq_nonneg c, sq_nonneg (c + d), sq_nonneg (c - d)]
  have hden_hi : Complex.normSq (denom δ τ) ≤ Cδ * τ.im ^ 2 := by
    have hns : Complex.normSq (denom δ τ) = (c * τ.re + d) ^ 2 + c ^ 2 * τ.im ^ 2 := by
      rw [hden_eq, Complex.normSq_apply, coe_re, coe_im]
      ring
    have hre2 : τ.re ^ 2 ≤ 1 / 4 := by nlinarith [hre_bounds.1, hre_bounds.2]
    have him2 : 3 ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have hcd2 : (c * τ.re + d) ^ 2 ≤ 2 * c ^ 2 * τ.re ^ 2 + 2 * d ^ 2 := by
      nlinarith [sq_nonneg (c * τ.re - d)]
    have hc_im : 2 * c ^ 2 * τ.re ^ 2 ≤ c ^ 2 * τ.im ^ 2 := by
      have : 2 * τ.re ^ 2 ≤ 1 / 2 := by linarith
      have : (1 / 2 : ℝ) ≤ τ.im ^ 2 := by linarith
      nlinarith [sq_nonneg c]
    have hd_im : 2 * d ^ 2 ≤ 8 * d ^ 2 * τ.im ^ 2 := by
      nlinarith [sq_nonneg d, him2]
    rw [hns]
    dsimp only [Cδ]
    nlinarith [sq_nonneg τ.im]
  let w : ℍ := posScaleH M hM (δ • τ)
  have hw_im_eq : w.im = (M : ℝ) * (δ • τ).im := posScaleH_im M hM (δ • τ)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := mod_cast hM
  have hw_hi : w.im ≤ 2 * (M : ℝ) * τ.im := by
    rw [hw_im_eq, ModularGroup.im_smul_eq_div_normSq]
    have hdiv : τ.im / Complex.normSq (denom δ τ) ≤ 2 * τ.im := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hw_lo : 1 / (Cδ * τ.im) ≤ w.im := by
    rw [hw_im_eq, ModularGroup.im_smul_eq_div_normSq]
    have h1 : 1 / (Cδ * τ.im) ≤ τ.im / (Cδ * τ.im ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : τ.im / (Cδ * τ.im ^ 2) ≤ τ.im / Complex.normSq (denom δ τ) :=
      div_le_div_of_nonneg_left hy_pos.le (by linarith) hden_hi
    exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hM1)
  rw [ModularGroup.im_smul_eq_div_normSq]
  by_cases hγ10 : γ 1 0 = 0
  · have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    rw [hγ10, mul_zero, sub_zero] at hdetγ
    have hd1 : (γ 1 1 : ℝ) ^ 2 = 1 := by
      have h0 : γ 0 0 ≠ 0 := fun h ↦ by simp [h] at hdetγ
      have h1 : γ 1 1 ≠ 0 := fun h ↦ by simp [h] at hdetγ
      have hsq : (γ 0 0) ^ 2 * (γ 1 1) ^ 2 = 1 := by
        linear_combination (γ 0 0 * γ 1 1 + 1) * hdetγ
      have hint : (γ 1 1) ^ 2 = 1 := by
        nlinarith [Int.one_le_abs h0, sq_abs (γ 0 0), Int.one_le_abs h1, sq_abs (γ 1 1)]
      exact_mod_cast hint
    have hdenγ : Complex.normSq (denom γ w) = 1 := by
      let dγ : ℝ := (γ 1 1 : ℝ)
      have h1 : denom γ w = (dγ : ℂ) := by
        simp [denom, hγ10, dγ]
      rw [h1, Complex.normSq_ofReal, ← sq]
      exact hd1
    rw [hdenγ, div_one]
    exact hw_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy_pos.le)
  · let cγ : ℝ := (γ 1 0 : ℝ)
    let dγ : ℝ := (γ 1 1 : ℝ)
    have hγ10_sq : (1 : ℝ) ≤ cγ ^ 2 := by
      have hint : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [Int.one_le_abs hγ10, sq_abs (γ 1 0)]
      dsimp only [cγ]
      exact_mod_cast hint
    have hdenγ : w.im ^ 2 ≤ Complex.normSq (denom γ w) := by
      have h1 : denom γ w = (cγ : ℂ) * (w : ℂ) + (dγ : ℂ) := by
        simp [denom, cγ, dγ]
      have h1_im : (denom γ w).im = cγ * w.im := by
        rw [h1]
        simp
      rw [Complex.normSq_apply, h1_im]
      nlinarith [sq_nonneg (denom γ w).re, sq_nonneg w.im]
    have hw_pos : 0 < w.im := w.im_pos
    calc w.im / Complex.normSq (denom γ w)
        ≤ w.im / w.im ^ 2 := div_le_div_of_nonneg_left hw_pos.le (sq_pos_of_pos hw_pos) hdenγ
      _ = 1 / w.im := by field_simp [hw_pos.ne']
      _ ≤ Cδ * τ.im := by
          rw [div_le_iff₀ hw_pos]
          have hmul := (div_le_iff₀ (by positivity : 0 < Cδ * τ.im)).mp hw_lo
          linarith
      _ ≤ max (2 * (M : ℝ)) Cδ * τ.im := mul_le_mul_of_nonneg_right (le_max_right _ _) hy_pos.le

lemma exists_petersson_self_exp_decay_on_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    ∃ (C a : ℝ), 0 < C ∧ 0 < a ∧ ∀ τ ∈ ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k ≤ C * Real.exp (-a * τ.im) := by
  let fN : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) k :=
    f.restrict (Subgroup.map_mono (Gamma_le_Gamma1 N))
  let g : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) k :=
    CuspForm.mcast rfl (CuspForm.translate fN (mapGL ℝ δ)) (Gamma_map_inv_conjAct_eq N δ).symm
  obtain ⟨a, ha, hbigO⟩ :=
    (CuspFormClass.zero_at_infty g).petersson_exp_decay_left k
      ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) g
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C₀, hC₀_ev⟩ := hbigO
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hC₀_ev
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  obtain ⟨B, hB⟩ :=
    CuspFormClass.petersson_bounded_left k ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) g g
  let Y₁ : ℝ := max Y₀ 1
  let C₁ : ℝ := max (max C₀ 1) (max B 1 * Real.exp (a * Y₁))
  refine ⟨C₁, a, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)), ha,
    fun τ _ ↦ ?_⟩
  have hg_eq : Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k = ‖petersson k g g τ‖ := by
    have hcoe : (⇑g : ℍ → ℂ) = ⇑f ∣[k] δ := by
      ext z
      exact (CuspForm.mcast_apply rfl (CuspForm.translate fN (mapGL ℝ δ))
        (Gamma_map_inv_conjAct_eq N δ).symm z).trans
        (congr_fun (CuspForm.coe_translate fN (mapGL ℝ δ)) z)
    rw [hcoe, petersson_self_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k))]
  rw [hg_eq]
  by_cases hy : Y₁ ≤ τ.im
  · have h1 : ‖petersson k g g τ‖ ≤ C₀ * Real.exp (-a * τ.im) := by
      have hspec := hY₀ τ.im ((le_max_left Y₀ 1).trans hy) τ rfl
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hspec
    have hC₀_le : C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.exp_pos _).le)
  · push Not at hy
    have hBτ : ‖petersson k g g τ‖ ≤ max B 1 := (hB τ).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (a * Y₁) * Real.exp (-a * τ.im) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖petersson k g g τ‖
        ≤ max B 1 * (Real.exp (a * Y₁) * Real.exp (-a * τ.im)) :=
          hBτ.trans (le_mul_of_one_le_right (by positivity) hexp)
      _ = (max B 1 * Real.exp (a * Y₁)) * Real.exp (-a * τ.im) := by ring
      _ ≤ C₁ * Real.exp (-a * τ.im) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The unnormalized Petersson self-pairing of $f$ over the $\Gamma_0(N)$ coset tiling of
$\mathcal{D}$. -/
@[expose] def gamma0PeterssonSelf {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : ℂ :=
  ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
    ∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k : ℝ) : ℂ)

/-- Definitional unfolding of `ThetaRankinSelberg.gamma0PeterssonSelf`. -/
theorem gamma0PeterssonSelf_def {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    gamma0PeterssonSelf f =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k : ℝ) : ℂ) := by
  unfold gamma0PeterssonSelf
  rfl

/-- The coset-integrated 2D lattice theta transform
$\Phi_{f, M}(t) = \sum_{q \in \mathrm{SL}_2(\mathbb{Z}) / \Gamma_0(N)\cdot\{\pm I\}}
\int_{\mathcal{D}} |(f \mid_k q^{-1})(\tau)|^2 y^k \theta(t; M(q^{-1}\cdot\tau))\,d\mu(\tau)$
for $M \ge 1$ and $t > 0$ (extended by $0$ outside $t > 0$). -/
@[expose] def scaledLatticeThetaIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (t : ℝ) : ℂ :=
  if hM : 0 < M then
    if 0 < t then
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ)) : ℝ) : ℂ)
    else 0
  else 0

/-- Value of `ThetaRankinSelberg.scaledLatticeThetaIntegral` for $M > 0$ and $t > 0$. -/
theorem scaledLatticeThetaIntegral_of_pos {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M t =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t
              ⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ),
                by simpa [mul_im] using
                  mul_pos (Nat.cast_pos.mpr hM) ((q.out)⁻¹ • τ).im_pos⟩ : ℝ) : ℂ) := by
  unfold scaledLatticeThetaIntegral posScaleH
  simp only [hM, ht, ↓reduceDIte, ↓reduceIte]

private lemma integrableOn_coset_theta_majorant {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ ModularGroup.fd, ∀ t ≥ t₀,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)) ≤ B := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := exists_petersson_self_exp_decay_on_fd f δ
  obtain ⟨K, _, hK⟩ := exists_im_smul_scale_le_mul_im δ hM
  let Cθ : ℝ := Real.jacobiTheta₃ 1 * (1 + 2 * Real.riemannPsi (t₀ / 2))
  have hCθ_nn : 0 ≤ Cθ :=
    mul_nonneg (Real.jacobiTheta₃_nonneg 1)
      (by linarith [Real.riemannPsi_nonneg (t₀ / 2)])
  let B : ℝ := Cf * (1 + Cθ * (2 + K / (a * t₀)))
  refine ⟨B, by positivity, fun τ hτ t ht ↦ ?_⟩
  let w : ℍ := posScaleH M hM (δ • τ)
  obtain ⟨γ, hγfd⟩ := ModularGroup.exists_smul_mem_fd w
  let w' : ℍ := γ • w
  have hw'_im_lo : (1 / 2 : ℝ) ≤ w'.im := one_half_le_im_of_mem_fd hγfd
  have hw'_im_hi : w'.im ≤ K * τ.im := hK τ hτ γ
  have hθ_le : Real.latticeTheta t w ≤ Real.latticeTheta t₀ w' :=
    (latticeTheta_anti_fst ht₀ ht w).trans_eq (Real.latticeTheta_smul t₀ γ w).symm
  have hsub := latticeTheta_sub_one_le_of_mem_fd ht₀ (w := w')
  have h2psi : 1 + 2 * Real.riemannPsi (t₀ / w'.im) = Real.jacobiTheta₃ (t₀ / w'.im) :=
    (Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (div_pos ht₀ w'.im_pos)).symm
  have hpsi_prod : Real.riemannPsi (t₀ * w'.im) ≤ Real.riemannPsi (t₀ / 2) :=
    riemannPsi_anti_local (half_pos ht₀) (by nlinarith)
  have hθ3_bound : Real.jacobiTheta₃ (t₀ / w'.im) ≤
      Real.jacobiTheta₃ 1 * (1 + Real.sqrt (w'.im / t₀)) := by
    simpa [one_div_div] using jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht₀ w'.im_pos)
  have hθ_w' : Real.latticeTheta t₀ w' ≤ Cθ * (1 + Real.sqrt (w'.im / t₀)) := by
    have h1 : Real.latticeTheta t₀ w' ≤
        Real.jacobiTheta₃ (t₀ / w'.im) * (1 + 2 * Real.riemannPsi (t₀ / 2)) := by
      nlinarith [Real.jacobiTheta₃_nonneg (t₀ / w'.im), hsub, h2psi, hpsi_prod]
    calc Real.latticeTheta t₀ w'
        ≤ (Real.jacobiTheta₃ 1 * (1 + Real.sqrt (w'.im / t₀))) *
            (1 + 2 * Real.riemannPsi (t₀ / 2)) :=
          h1.trans (mul_le_mul_of_nonneg_right hθ3_bound
            (by linarith [Real.riemannPsi_nonneg (t₀ / 2)]))
      _ = Cθ * (1 + Real.sqrt (w'.im / t₀)) := by ring
  have hsqrt_le : 1 + Real.sqrt (w'.im / t₀) ≤ 2 + K * τ.im / t₀ := by
    have h1 : Real.sqrt (w'.im / t₀) ≤ 1 + w'.im / t₀ := by
      nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht₀.le),
        sq_nonneg (Real.sqrt (w'.im / t₀) - 1)]
    have h2 : w'.im / t₀ ≤ K * τ.im / t₀ := div_le_div_of_nonneg_right hw'_im_hi ht₀.le
    linarith
  have hexp_lin : (2 + K * τ.im / t₀) * Real.exp (-a * τ.im) ≤ 2 + K / (a * t₀) := by
    have ha_le : a * τ.im ≤ Real.exp (a * τ.im) := by
      linarith [Real.add_one_le_exp (a * τ.im)]
    have h1 : Real.exp (-a * τ.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
    have h2 : (K * τ.im / t₀) * Real.exp (-a * τ.im) ≤ K / (a * t₀) := by
      rw [show -a * τ.im = -(a * τ.im) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc K * τ.im / t₀ = (K / (a * t₀)) * (a * τ.im) := by field_simp [ha.ne', ht₀.ne']
        _ ≤ (K / (a * t₀)) * Real.exp (a * τ.im) :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
    nlinarith
  calc Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t w
      ≤ (Cf * Real.exp (-a * τ.im)) * (Cθ * (2 + K * τ.im / t₀)) :=
        mul_le_mul (hf_dec τ hτ) (hθ_le.trans (hθ_w'.trans
          (mul_le_mul_of_nonneg_left hsqrt_le hCθ_nn))) (Real.latticeTheta_nonneg t w)
          (by positivity)
    _ = Cf * (Cθ * ((2 + K * τ.im / t₀) * Real.exp (-a * τ.im))) := by ring
    _ ≤ Cf * (1 + Cθ * (2 + K / (a * t₀))) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp_lin hCθ_nn]

lemma measurable_coset_theta_integrand {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    Continuous fun τ : ℍ ↦
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)) := by
  have hsmul : Continuous fun τ : ℍ ↦ δ • τ := by
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ δ)
  have hpet_cont : Continuous fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k := by
    have h1 : (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) =
        fun τ ↦ (petersson k (⇑f) (⇑f) (δ • τ)).re := by
      ext τ
      rw [← petersson_slash_SL, petersson_self_eq_ofReal, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp
      ((petersson_continuous k (ModularFormClass.continuous f)
        (ModularFormClass.continuous f)).comp hsmul)
  let wMap : ℍ → ℍ := fun τ ↦ posScaleH M hM (δ • τ)
  have hwMap : Continuous wMap := (continuous_posScaleH M hM).comp hsmul
  have hcoord : Continuous fun τ : ℍ ↦ (t, (wMap τ).re, (wMap τ).im) :=
    continuous_const.prodMk ((UpperHalfPlane.continuous_re.comp hwMap).prodMk
      (UpperHalfPlane.continuous_im.comp hwMap))
  have hθ_cont : Continuous fun τ : ℍ ↦ Real.latticeTheta t (wMap τ) :=
    (Real.contDiffOn_latticeTheta.continuousOn.comp_continuous hcoord
      fun τ ↦ ⟨ht, mem_univ _, (wMap τ).im_pos⟩).congr fun τ ↦ by
      simp only [Function.comp_apply, UpperHalfPlane.re_add_im (wMap τ),
        UpperHalfPlane.ofComplex_apply]
  exact hpet_cont.mul hθ_cont

lemma integrableOn_petersson_self_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    IntegrableOn (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k)
      ModularGroup.fd volume := by
  have h := (integrableOn_petersson_slash_left k ((Gamma1 N).map (mapGL ℝ)) f f δ).re
  refine h.congr_fun (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only
  rw [petersson_self_eq_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

lemma integrableOn_coset_theta_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℍ ↦
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)))
      ModularGroup.fd volume := by
  obtain ⟨B, _, hB⟩ := integrableOn_coset_theta_majorant f δ hM ht
  exact IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
    ((measurable_coset_theta_integrand f δ hM ht).aestronglyMeasurable.restrict) B
    ((ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr (ae_of_all _ fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
        (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t _))]
      exact hB τ hτ t le_rfl))

/-- Integrability on $\mathcal{D}$ of `|(f ∣_k δ)(τ)|² y^k (θ(t; M(δ • τ)) - 1)` for $M > 0$ and
$t > 0$. -/
theorem integrableOn_coset_theta_sub_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        (Real.latticeTheta t
          ⟨(M : ℂ) * ((δ • τ : ℍ) : ℂ),
            by simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) (δ • τ).im_pos⟩ - 1))
      ModularGroup.fd volume := by
  refine ((integrableOn_coset_theta_fd f δ hM ht).sub
    (integrableOn_petersson_self_fd f δ)).congr_fun
    (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only [Pi.sub_apply, posScaleH]
  ring

/-- Difference `scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f` as a coset sum of
integrals of `|(f ∣_k q⁻¹)(τ)|² y^k (θ(t; M(q⁻¹ • τ)) - 1)` for $M > 0$ and $t > 0$. -/
theorem scaledLatticeThetaIntegral_sub_eq_sum_setIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            (Real.latticeTheta t
              ⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ),
                by simpa [mul_im] using
                  mul_pos (Nat.cast_pos.mpr hM) ((q.out)⁻¹ • τ).im_pos⟩ - 1) : ℝ) : ℂ) := by
  rw [scaledLatticeThetaIntegral_of_pos f hM ht, gamma0PeterssonSelf_def, ← Complex.ofReal_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let δ : SL(2, ℤ) := (q.out)⁻¹
  change (∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t (posScaleH M hM (δ • τ))) -
    (∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) =
    ∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * (Real.latticeTheta t (posScaleH M hM (δ • τ)) - 1)
  rw [← MeasureTheory.integral_sub (integrableOn_coset_theta_fd f δ hM ht)
    (integrableOn_petersson_self_fd f δ)]
  refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
  ring

lemma continuousOn_scaledLatticeThetaIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (scaledLatticeThetaIntegral f M) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ (ht₀ : 0 < t₀) ↦ ?_
  have hev : scaledLatticeThetaIntegral f M =ᶠ[𝓝 t₀] fun t ↦
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ)) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t (ht : 0 < t)
    simp only [scaledLatticeThetaIntegral, hM, ht, ↓reduceDIte, ↓reduceIte]
  refine ContinuousAt.congr ?_ hev.symm
  have hsum_cont : ContinuousAt
      (fun t : ℝ ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) t₀ := by
    have hq_cont : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ContinuousAt
        (fun t : ℝ ↦ ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) t₀ := fun q ↦ by
      obtain ⟨B, _, hB⟩ := integrableOn_coset_theta_majorant f (q.out)⁻¹ hM (half_pos ht₀)
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
        exact (measurable_coset_theta_integrand f (q.out)⁻¹ hM
          ((half_pos ht₀).trans ht)).aestronglyMeasurable.restrict
      · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
        refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
          (ae_of_all _ fun τ hτ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
          (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t _))]
        exact hB τ hτ t ht.le
      · exact integrableOn_const ModularGroup.volume_fd_lt_top.ne
      · refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
          (ae_of_all _ fun τ _ ↦ ?_)
        exact continuousAt_const.mul
          ((Real.contDiffOn_latticeTheta_fst _).continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds ht₀))
    classical
    let Fq : SL(2, ℤ) ⧸ (Gamma0 N).withCenter → ℝ → ℝ := fun q t ↦
      ∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))
    refine Finset.induction_on (motive := fun s ↦ ContinuousAt (fun t : ℝ ↦ ∑ q ∈ s, Fq q t) t₀)
      Finset.univ (by simpa using continuousAt_const) fun q s hq ih ↦ ?_
    refine ((hq_cont q).add ih).congr (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply, Fq]
    exact (Finset.sum_insert (f := fun x ↦ Fq x t) hq).symm
  exact Complex.continuous_ofReal.continuousAt.comp hsum_cont

end AnalyticRankExpDecay.ThetaRankinSelberg

end

end
