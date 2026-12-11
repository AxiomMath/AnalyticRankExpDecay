/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/EulerSystems/Kato/RankinSelbergNonvanishing.lean`.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation


public import AnalyticRankExpDecay.ModularForms.RankinSelberg.Continuation

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.StripParseval -- shake: keep
public import AnalyticRankExpDecay.ModularForms.RankinSelberg.Unfolding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# The Rankin–Selberg unfolding and the entire regularization

For a cusp form `f ∈ S_k(Γ₁(N), χ)` with `k ≥ 1`, the continuation
`R_f = rankinSelbergContinuation f` of `RankinSelberg/Continuation.lean` is identified on
`Re s > 1` with the classical Rankin–Selberg series: `R_f(s) = L(2s, 1_N) ∑ ‖a_n(f)‖² n^{-(s+k-1)}`
(`rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries`). The proof unfolds the
coset-integrated theta transforms with the Möbius theta kernel of `RankinSelberg/Unfolding.lean`
for real `s > 1` and extends by the identity theorem. Then `(s - 1) R_f(s)` is extended to an entire
function `entireRankinSelbergReg f`, the Mellin pole at `s = 0` being cancelled by the zero of
`1/Γ` (`1/(s Γ(s)) = 1/Γ(s + 1)`).

## Main results

* `rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries`: the unfolding on `Re s > 1`.
* `entireRankinSelbergReg`, `differentiable_entireRankinSelbergReg`,
  `entireRankinSelbergReg_eq_sub_one_mul`: the entire function equal to `(s - 1) R_f(s)` away from
  `s ∈ {0, 1}`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I, II*, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup AnalyticRankExpDecay.ThetaRankinSelberg

open scoped MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace ModularForm

/-! ### The unfolding on `Re s > 1` -/

private lemma strip_lintegral_normSq_im_rpow {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) := by
  have h1per : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  have hcoeff0 := CuspFormClass.qExpansion_coeff_zero f zero_lt_one h1per
  let Spos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  let mkH : Spos → ℍ := fun p ↦ mkReIm p.1.1 p.2
  have hmkH_cont : Continuous mkH := by
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous fun p : Spos ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    fun_prop
  let Fprod : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if hp : p ∈ Spos then
    ENNReal.ofReal (‖f (mkH ⟨p, hp⟩)‖ ^ 2 * p.2 ^ (σ + (k : ℝ) - 2)) else 0
  have hFprod_meas : Measurable Fprod := by
    have hf_sub : Measurable fun p : {p : ℝ × ℝ | 0 < p.2} ↦
        ENNReal.ofReal (‖f (mkH p)‖ ^ 2 * p.1.2 ^ (σ + (k : ℝ) - 2)) := by
      have hy_cont : Continuous fun p : Spos ↦ p.1.2 :=
        continuous_snd.comp (continuous_subtype_val (p := fun q : ℝ × ℝ ↦ 0 < q.2))
      exact ENNReal.measurable_ofReal.comp ((((ModularFormClass.continuous f).comp
        hmkH_cont).norm.pow 2).mul (hy_cont.rpow_const fun p ↦ Or.inl p.2.ne')).measurable
    exact Measurable.dite hf_sub measurable_const
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
        continuous_snd).measurableSet
  have hdens_eq : ∀ z : ℍ,
      (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (z.im ^ (-2 : ℝ)) :=
    fun z ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg z.im_pos.le]
      norm_num
  have hmeas_dens :
      Measurable (fun z : ℍ ↦ (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [funext hdens_eq]
    exact ENNReal.measurable_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).measurable
  have hmeas_int :
      Measurable (fun z : ℍ ↦ ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
        (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
  have hvol : ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), Fprod p ∂(volume : Measure (ℝ × ℝ)) := by
    rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_dens
      hmeas_int measurableSet_openUnitStrip]
    let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe,
        by rw [UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap]⟩
    let Φ : ℂ → ℝ≥0∞ := fun z ↦ Fprod (Complex.measurableEquivRealProd z)
    have hpt : ∀ z : ℍ, (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) = Φ (z : ℂ) := fun z ↦ by
      have hy : 0 < z.im := z.im_pos
      have hz_mem : (z.re, z.im) ∈ Spos := hy
      have hz_eq : mkH ⟨(z.re, z.im), hz_mem⟩ = z := UpperHalfPlane.ext (UpperHalfPlane.re_add_im z)
      rw [hdens_eq z, ← ENNReal.ofReal_mul (by positivity)]
      simp only [Φ, Fprod, Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, hz_mem, ↓reduceDIte, hz_eq, Complex.normSq_eq_norm_sq]
      congr 1
      rw [show z.im ^ (-2 : ℝ) * (‖f z‖ ^ 2 * z.im ^ (σ + (k : ℝ))) =
          ‖f z‖ ^ 2 * (z.im ^ (-2 : ℝ) * z.im ^ (σ + (k : ℝ))) by ring, ← Real.rpow_add hy]
      congr 2
      ring
    trans ∫⁻ z in openUnitStrip, Φ (z : ℂ) ∂(volume.comap UpperHalfPlane.coe)
    · exact lintegral_congr hpt
    rw [hmp.setLIntegral_comp_emb UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
        Φ openUnitStrip,
      Measure.restrict_restrict
        (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
          measurableSet_openUnitStrip),
      Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
      show UpperHalfPlane.coe '' openUnitStrip =
        Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) from
        Set.ext fun z ↦ ⟨fun ⟨τ, hτ, hcoe⟩ ↦ hcoe ▸ ⟨hτ, τ.im_pos⟩,
          fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩]
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding Fprod _
  rw [hvol, Measure.volume_eq_prod, setLIntegral_prod_symm _ hFprod_meas.aemeasurable]
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) 1, Fprod (x, y) =
      ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ∑' n : ℕ, ENNReal.ofReal
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y))) := by
    intro y (hy : 0 < y)
    have hcont_x : Continuous fun x : ℝ ↦ ‖f (mkReIm x hy)‖ ^ 2 :=
      ((ModularFormClass.continuous f).comp (continuous_mkReIm hy)).norm.pow 2
    have hcongr_x : ∀ x : ℝ, Fprod (x, y) =
        ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2) := by
      intro x
      have hmem : (x, y) ∈ Spos := hy
      simp only [Fprod, hmem, ↓reduceDIte, mkH]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simp_rw [hcongr_x]
    rw [lintegral_const_mul (ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)))
      (f := fun x : ℝ ↦ ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hcont_x.measurable)]
    congr 1
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_x.integrableOn_Ioc
        (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hparseval := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (f := f)
      zero_lt_one (SlashInvariantFormClass.periodic_comp_ofComplex f h1per)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
    simp only [inv_one, one_mul, div_one] at hparseval
    have hmk_eq : (∫ x in (0 : ℝ)..1, ‖f (mkReIm x hy)‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, ‖f ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 := rfl
    rw [hmk_eq, ← hparseval.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hparseval.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hinner y hy]
  have hpull : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) *
        (∑' n : ℕ, ENNReal.ofReal
          (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) := by
    intro y (hy : 0 < y)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hpull y hy,
    lintegral_tsum fun n ↦ by fun_prop]
  have hsk_pos : 0 < σ + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmode : ∀ n : ℕ, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y))))) =
      ENNReal.ofReal (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1)) *
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h4pi : 0 < 4 * Real.pi := by positivity
      have hr : 0 < 4 * Real.pi * (n : ℝ) := by positivity
      simp_rw [show σ + (k : ℝ) - 2 = (σ + (k : ℝ) - 1) - 1 by ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul (ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2))
        (f := fun y : ℝ ↦ ENNReal.ofReal
          (y ^ ((σ + (k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) (by fun_prop),
        lintegral_ofReal_rpow_mul_exp_neg hsk_pos hr, ← ENNReal.ofReal_mul (sq_nonneg _),
        Real.mul_rpow h4pi.le hn_pos.le]
      congr 1
      ring
  rw [tsum_congr hmode]
  have hsum_ls : Summable fun n : ℕ ↦
      ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)) := by
    have hw : (k : ℝ) < ((σ + (k : ℝ) - 1 : ℝ) : ℂ).re := by
      simp only [ofReal_re]
      linarith
    refine (LSeriesSummable_norm_sq_qExpansion_coeff f hw).norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_ls.mul_left _), tsum_mul_left]

private lemma completedRankinSelberg_real_gt_one {N : ℕ} [NeZero N] {k : ℕ}
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) {σ : ℝ} (hσ : 1 < σ) :
    completedRankinSelberg f (σ : ℂ) =
      rankinSelbergArchFactor k (σ : ℂ) * (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) *
        normSqCoeffLSeries f (σ : ℂ) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have h1per : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  let gd : {x // x ∈ N.divisors} → ℝ → ℝ := fun d t ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
    ∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
      (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)
  have hgd_eq : ∀ (d : {x // x ∈ N.divisors}) {t : ℝ} (ht : 0 < t),
      scaledLatticeThetaIntegral f (N / d.1) ((d.1 : ℝ) * t) - gamma0PeterssonSelf f =
        (gd d t : ℂ) := fun d {t} ht ↦ scaledLatticeThetaIntegral_sub_eq_sum_setIntegral f
    (divPos d.2) (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2)) ht)
  have hmellin_d : ∀ d : {x // x ∈ N.divisors},
      (d.1 : ℂ) ^ (-(σ : ℂ)) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * gd d t : ℝ) : ℂ) := fun d ↦ by
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hm := P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])
    have hcomp := mellin_comp_mul_left (fun t ↦ P.f t - P.f₀) (σ : ℂ)
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2))
    rw [hm.2, Complex.ofReal_natCast, smul_eq_mul] at hcomp
    rw [← hcomp, mellin]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans integral_ofReal
    simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgd_eq d ht, smul_eq_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
    rfl
  have hint_d : ∀ d ∈ N.divisors.attach, IntegrableOn
      (fun t : ℝ ↦ (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (t ^ (σ - 1) * gd d t)) (Ioi 0) volume := fun d _ ↦ by
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hmc := (MellinConvergent.comp_mul_left (f := fun u ↦ P.f u - P.f₀)
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2))).mpr
      (P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])).1
    exact Integrable.const_mul (IntegrableOn.congr_fun hmc.re (fun t (ht : 0 < t) ↦ by
      simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgd_eq d ht, smul_eq_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
        ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]) measurableSet_Ioi) _
  let G : ℝ → ℝ := fun t ↦ ∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) * gd d t
  have hsum_int : (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) *
        (d.1 : ℂ) ^ (-(σ : ℂ)) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * G t : ℝ) : ℂ) := by
    have hrw : ∀ d ∈ N.divisors.attach,
        (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℂ) * (d.1 : ℂ) ^ (-(σ : ℂ)) *
          (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), (ArithmeticFunction.moebius d.1 : ℝ) * (t ^ (σ - 1) * gd d t) :
          ℝ) : ℂ) := fun d _ ↦ by
      rw [mul_assoc, hmellin_d d, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
        ← MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl hrw, ← Complex.ofReal_sum, ← MeasureTheory.integral_finsetSum _ hint_d]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hGt_eq : ∀ {t : ℝ} (ht : 0 < t), 0 ≤ G t ∧ ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
      ∫⁻ w in gamma0Domain N, ENNReal.ofReal
        (Complex.normSq (f w) * w.im ^ (k : ℤ) * ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)) := by
    intro t ht
    let K : ℍ → ℝ := fun w ↦
      Complex.normSq (f w) * w.im ^ (k : ℤ) * ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)
    have hker_nn : ∀ w : ℍ, 0 ≤ moebiusThetaKernel N t w := fun w ↦ by
      rw [moebiusThetaKernel_eq_tsum_coprime ht w]
      exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hK_nn : ∀ w : ℍ, 0 ≤ K w := fun w ↦
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _))
        (mul_nonneg (by positivity) (hker_nn w))
    have hq_all : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        IntegrableOn (fun τ : ℍ ↦ K ((q.out)⁻¹ • τ)) ModularGroup.fd volume ∧
        (2 : ℝ)⁻¹ * (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) *
          ∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
            (Real.latticeTheta ((d.1 : ℝ) * t)
              (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)) =
        ∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ) := fun q ↦ by
      have hint_q : ∀ d ∈ N.divisors.attach, IntegrableOn
          (fun τ : ℍ ↦ (2 : ℝ)⁻¹ * ((ArithmeticFunction.moebius
            (d : {x // x ∈ N.divisors}).1 : ℝ) *
            (Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
              (Real.latticeTheta ((d.1 : ℝ) * t)
                (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1))))
          ModularGroup.fd volume := fun d _ ↦
        ((integrableOn_coset_theta_sub_one f (q.out)⁻¹ (divPos d.2)
          (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2)) ht)).const_mul _).const_mul _
      have hpt_eq : ∀ τ : ℍ, (∑ d ∈ N.divisors.attach,
          (2 : ℝ)⁻¹ * ((ArithmeticFunction.moebius d.1 : ℝ) *
            (Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
              (Real.latticeTheta ((d.1 : ℝ) * t)
                (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)))) =
          K ((q.out)⁻¹ • τ) := fun τ ↦ by
        have hpet : Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) =
            Complex.normSq (f ((q.out)⁻¹ • τ)) * ((q.out)⁻¹ • τ).im ^ (k : ℤ) := by
          have h := petersson_slash_SL (k : ℤ) (⇑f) (⇑f) (q.out)⁻¹ τ
          rw [petersson_self_eq_ofReal, petersson_self_eq_ofReal] at h
          exact Complex.ofReal_injective h
        simp only [K, moebiusThetaKernel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hpet]
        ring
      refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hint_q) (fun τ _ ↦ hpt_eq τ)
        ModularGroup.isClosed_fd.measurableSet, ?_⟩
      rw [Finset.mul_sum, Finset.sum_congr rfl fun d _ ↦ by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul],
        ← MeasureTheory.integral_finsetSum _ hint_q]
      exact setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hpt_eq τ
    have hG_q : (2 : ℝ)⁻¹ * G t = ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ) := by
      simp only [G, gd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by simpa only [Finset.mul_sum] using (hq_all q).2
    have hhalf_nn : 0 ≤ (2 : ℝ)⁻¹ * G t := by
      rw [hG_q]
      exact Finset.sum_nonneg fun q _ ↦
        setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn _
    refine ⟨by linarith, ?_⟩
    rw [hG_q, ENNReal.ofReal_sum_of_nonneg fun q _ ↦
      setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn _]
    have hq_lint : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ENNReal.ofReal (∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ)) =
          ∫⁻ w in ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ), ENNReal.ofReal (K w) :=
      fun q ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hq_all q).1 (ae_of_all _ fun _ ↦ hK_nn _),
          setLIntegral_congr ModularGroup.fd_ae_eq_fdo,
          (measurePreserving_smul ((q.out : SL(2, ℤ)))⁻¹ (volume : Measure ℍ)).setLIntegral_comp_emb
            (measurableEmbedding_const_smul _) (fun w ↦ ENNReal.ofReal (K w)) ModularGroup.fdo,
          Set.image_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hq_lint q,
      ← lintegral_biUnion_finset
        (s := (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 N).withCenter)))
        ((pairwise_disjoint_gamma0Domain_pieces N).set_pairwise _)
        (fun q _ ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet),
      show (⋃ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 N).withCenter)),
        ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) = gamma0Domain N by
        simp [gamma0Domain]]
  let Ψ : {g : ℕ // 0 < g ∧ Nat.Coprime g N} → ℝ → ℍ → ℝ≥0∞ := fun g t z ↦
    ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ) *
      Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t / ((N : ℝ) * z.im)))
  have hΨ_cont : ∀ g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, Continuous fun tz : ℝ × ℍ ↦
      Complex.normSq (f tz.2) * tz.2.im ^ (k : ℤ) *
        Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * tz.1 / ((N : ℝ) * tz.2.im)) := fun g ↦
    ((Complex.continuous_normSq.comp ((ModularFormClass.continuous f).comp continuous_snd)).mul
      ((UpperHalfPlane.continuous_im.comp continuous_snd).zpow₀ _ fun tz ↦
        Or.inl tz.2.im_ne_zero)).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).div
        (continuous_const.mul (UpperHalfPlane.continuous_im.comp continuous_snd)) fun tz ↦
          mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) tz.2.im_ne_zero))
  have hΨ_meas : ∀ g,
      Measurable (fun tz : ℝ × ℍ ↦ ENNReal.ofReal (tz.1 ^ (σ - 1)) * Ψ g tz.1 tz.2) :=
    fun g ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (hΨ_cont g).measurable)
  have hΨ_meas_z : ∀ g t, Measurable (Ψ g t) := fun g t ↦ ENNReal.measurable_ofReal.comp
    ((hΨ_cont g).comp (continuous_const.prodMk continuous_id)).measurable
  have hunfold_t : ∀ {t : ℝ} (ht : 0 < t), ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
      ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∫⁻ z in openUnitStrip, Ψ g t z := fun {t} ht ↦ by
    rw [(hGt_eq ht).2]
    have hpt : ∀ w : ℍ, ENNReal.ofReal (Complex.normSq (f w) * w.im ^ (k : ℤ) *
          ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)) =
        ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∑' c : G0Proj N ⧸ HInftyProj N,
          Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) := fun w ↦ by
      rw [ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        half_moebiusThetaKernel_eq_tsum_cosets ht w, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c ↦ ?_
      obtain ⟨γ, hγ_mem, hγ_mk⟩ := Subgroup.mem_map.mp ((c.out : G0Proj N)⁻¹ : G0Proj N).2
      dsimp only [Ψ]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        show ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) = γ • w by
          rw [← hγ_mk]
          exact UpperHalfPlane.pslMk_smul γ w,
        petersson_self_gamma0_smul f hfχ hγ_mem w]
    simp_rw [hpt]
    have hmeas_gc : ∀ (g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}) (c : G0Proj N ⧸ HInftyProj N),
        Measurable fun w : ℍ ↦ Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) :=
      fun g c ↦ (hΨ_meas_z g t).comp (measurable_const_smul _)
    rw [lintegral_tsum fun g ↦ (Measurable.tsum fun c ↦ hmeas_gc g c).aemeasurable]
    refine tsum_congr fun g ↦ ?_
    rw [lintegral_tsum fun c ↦ (hmeas_gc g c).aemeasurable]
    let hFD_G0 : IsFundamentalDomain (G0Proj N) (gamma0Domain N) (volume : Measure ℍ) :=
      ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
    have hc_emb : ∀ c : G0Proj N ⧸ HInftyProj N,
        ∫⁻ w in gamma0Domain N, Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) =
          ∫⁻ z in ((c.out : G0Proj N))⁻¹ • gamma0Domain N, Ψ g t z := fun c ↦ by
      change ∫⁻ w in gamma0Domain N, Ψ g t (((c.out : G0Proj N)⁻¹ : G0Proj N) • w) = _
      rw [(measurePreserving_smul ((c.out : G0Proj N))⁻¹
        (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (Ψ g t) (gamma0Domain N), Set.image_smul]
    simp_rw [hc_emb]
    have haedisj : Pairwise fun c₁ c₂ : G0Proj N ⧸ HInftyProj N ↦ AEDisjoint (volume : Measure ℍ)
        (((c₁.out : G0Proj N))⁻¹ • gamma0Domain N) (((c₂.out : G0Proj N))⁻¹ • gamma0Domain N) :=
      fun c₁ c₂ hne ↦ hFD_G0.aedisjoint fun hinv ↦ hne <| by
        rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, inv_injective hinv]
    rw [← lintegral_iUnion₀
      (fun c ↦ (measurableSet_gamma0Domain N).nullMeasurableSet.smul _) haedisj]
    refine (hFD_G0.subgroup_iUnion_out_inv_smul (HInftyProj N)).setLIntegral_eq
      (isFundamentalDomain_openUnitStrip N) (Ψ g t) fun h z ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
    change Ψ g t ((((h : G0Proj N) : PSL(2, ℤ)) • z)) = Ψ g t z
    rw [← hn, translationG0Proj_zpow_smul]
    let A : SL(2, ℤ) := ModularGroup.T ^ n
    have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, n], ![0, 1]] :=
      ModularGroup.coe_T_zpow n
    have hTn : A ∈ Gamma1 N := by simp [Gamma1_mem, hA]
    have hf_per : f ((n : ℝ) +ᵥ z) = f z := by
      have hslash := SlashInvariantFormClass.slash_action_eq f (mapGL ℝ A)
        (Subgroup.mem_map_of_mem (mapGL ℝ) hTn)
      change ⇑f ∣[(k : ℤ)] A = ⇑f at hslash
      have h1 := congrFun hslash z
      have hsm : A • z = (n : ℝ) +ᵥ z := by
        rw [← UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
          TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
      rw [ModularForm.SL_slash_apply, hsm,
        show denom (A : GL (Fin 2) ℝ) z = 1 by simp [denom, hA], one_zpow, mul_one] at h1
      exact h1
    simp [Ψ, hf_per, UpperHalfPlane.vadd_im]
  have hint_halfG : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrable_finsetSum _ hint_d).const_mul (2 : ℝ)⁻¹) (fun t _ ↦ by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring) measurableSet_Ioi
  have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_eq ht).1)
  have hG1 := Real.Gamma_pos_of_pos hσ_pos
  have hG2 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < σ + (k : ℝ) - 1)
  have hlint_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) =
      ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ *
        (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        (∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) *
        (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_halfG
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_eq ht).1)),
      setLIntegral_congr_fun (g := fun t ↦ ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N},
        ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ by
          rw [show (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) = t ^ (σ - 1) * ((2 : ℝ)⁻¹ * G t) by ring,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hunfold_t ht, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun g ↦
            (lintegral_const_mul (ENNReal.ofReal (t ^ (σ - 1))) (hΨ_meas_z g t)).symm,
      lintegral_tsum fun g ↦ (hΨ_meas g).lintegral_prod_right'.aemeasurable]
    have hg_eval : ∀ g : {g : ℕ // 0 < g ∧ Nat.Coprime g N},
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) =
          ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ)) *
            ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
              ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) :=
      fun g ↦ by
        rw [lintegral_lintegral_swap (hΨ_meas g).aemeasurable]
        have hz_eval : ∀ z : ℍ, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) =
            ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ))) *
              ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) := fun z ↦ by
          let r : ℝ := Real.pi * (g.1 : ℝ) ^ 2 / ((N : ℝ) * z.im)
          have hg_pos : 0 < (g.1 : ℝ) := Nat.cast_pos.mpr g.2.1
          have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
          have hr_pos : 0 < r := by positivity
          have hmeas_rexp : Measurable (fun t : ℝ ↦
              ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t)))) :=
            ENNReal.measurable_ofReal.comp (by fun_prop)
          rw [setLIntegral_congr_fun (g := fun t ↦
                ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ)) *
                  ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t))))
              measurableSet_Ioi fun t (ht : 0 < t) ↦ by
                dsimp only [Ψ, r]
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul
                  (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _))]
                congr 1
                rw [show -Real.pi * (g.1 : ℝ) ^ 2 * t / ((N : ℝ) * z.im) =
                  -(Real.pi * (g.1 : ℝ) ^ 2 / ((N : ℝ) * z.im) * t) by ring]
                ring,
            lintegral_const_mul _ hmeas_rexp,
            lintegral_ofReal_rpow_mul_exp_neg hσ_pos hr_pos,
            ← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1r : r ^ (-σ) =
              (N : ℝ) ^ σ * z.im ^ σ * Real.pi ^ (-σ) * (g.1 : ℝ) ^ (-(2 * σ)) := by
            rw [Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le,
              show r⁻¹ = (N : ℝ) * z.im * (Real.pi⁻¹ * ((g.1 : ℝ) ^ 2)⁻¹) by
                dsimp only [r]
                field_simp [Real.pi_ne_zero, hg_pos.ne', hN_pos.ne', z.im_ne_zero],
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hN_pos.le z.im_pos.le, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
              Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (g.1 : ℝ) 2,
              ← Real.rpow_mul hg_pos.le, ← Real.rpow_neg hg_pos.le]
            push_cast
            ring
          rw [show Complex.normSq (f z) * z.im ^ (k : ℤ) * (r ^ (-σ) * Real.Gamma σ) =
              r ^ (-σ) * Real.Gamma σ * Complex.normSq (f z) * z.im ^ (k : ℤ) by ring, h1r,
            show (N : ℝ) ^ σ * z.im ^ σ * Real.pi ^ (-σ) * (g.1 : ℝ) ^ (-(2 * σ)) * Real.Gamma σ *
                Complex.normSq (f z) * z.im ^ (k : ℤ) =
              (N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ)) *
                (Complex.normSq (f z) * (z.im ^ (k : ℤ) * z.im ^ σ)) by ring,
            ← Real.rpow_intCast z.im (k : ℤ), Int.cast_natCast, ← Real.rpow_add z.im_pos, add_comm]
        simp_rw [hz_eval]
        have hmeas_z : Measurable (fun z : ℍ ↦
            ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
          ENNReal.measurable_ofReal.comp
            ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
              (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
        rw [lintegral_const_mul _ hmeas_z, strip_lintegral_normSq_im_rpow f hσ,
          ← ENNReal.ofReal_mul (by positivity)]
    rw [tsum_congr hg_eval]
    have hsum_g : Summable fun g : {g : ℕ // 0 < g ∧ Nat.Coprime g N} ↦
        (g.1 : ℝ) ^ (-(2 * σ)) := by
      have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * σ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      exact (hp.comp_injective Subtype.val_injective).congr fun g ↦ by
        simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg g.1)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hsum_g.mul_left ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ)).mul_right _)]
    congr 1
    simp_rw [mul_assoc ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ)]
    rw [tsum_mul_left, tsum_mul_right]
    ring
  have hrhs_nn : 0 ≤ (N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ *
      (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
      (∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) *
      (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) :=
    mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      (tsum_nonneg fun _ ↦ by positivity)
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint_eq
  have hLF_eq : (((∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) : ℝ) : ℂ) =
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) := by
    have h2σ : 1 < (2 * (σ : ℂ)).re := by
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith
    rw [DirichletCharacter.LFunction_eq_LSeries _ h2σ, LSeries, Complex.ofReal_tsum]
    change (∑' x : ↑{g : ℕ | 0 < g ∧ Nat.Coprime g N}, (((x.1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) = _
    rw [tsum_subtype {g : ℕ | 0 < g ∧ Nat.Coprime g N}
      (fun g : ℕ ↦ (((g : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ))]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rw [LSeries.term_of_ne_zero hn]
      by_cases hcop : Nat.Coprime n N
      · rw [Set.indicator_of_mem (s := {g : ℕ | 0 < g ∧ Nat.Coprime g N}) ⟨hn_pos, hcop⟩,
          show (1 : DirichletCharacter ℂ N) n = 1 from
            MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop), one_div,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rw [Complex.cpow_neg]
      · simp [hn_pos, hcop, show (1 : DirichletCharacter ℂ N) n = 0 from
          MulChar.map_nonunit _ fun hu ↦ hcop ((ZMod.isUnit_iff_coprime n N).mp hu)]
  have hNS_eq : (((∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
      (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) : ℝ) : ℂ) = normSqCoeffLSeries f (σ : ℂ) := by
    rw [normSqCoeffLSeries_def, LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f zero_lt_one h1per]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
        Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
      push_cast
      rw [Complex.cpow_neg]
  have harch_eq : (((Real.pi ^ (-σ) * Real.Gamma σ *
      (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1)) : ℝ) : ℂ) =
      rankinSelbergArchFactor k (σ : ℂ) := by
    rw [rankinSelbergArchFactor_def]
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi), ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hN_cancel : (N : ℂ) ^ (-(σ : ℂ)) * (((N : ℝ) ^ σ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg N), Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)), neg_add_cancel,
      Complex.cpow_zero]
  rw [completedRankinSelberg_def, hsum_int, mul_right_comm ((2 : ℂ)⁻¹),
    show (2 : ℂ)⁻¹ * ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * G t : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) : ℝ) : ℂ) by
      rw [MeasureTheory.integral_const_mul]
      push_cast
      rfl,
    hreal_eq, ← harch_eq]
  simp only [Complex.ofReal_mul]
  rw [hLF_eq, hNS_eq]
  linear_combination
    (((Real.pi ^ (-σ) : ℝ) : ℂ) * (Real.Gamma σ : ℂ) *
      (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ) * (Real.Gamma (σ + (k : ℝ) - 1) : ℂ) *
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) * normSqCoeffLSeries f (σ : ℂ)) *
      hN_cancel

/-- **Rankin–Selberg Dirichlet-series unfolding**: for any cusp form
$f \in S_k(\Gamma_1(N), \chi)$ of weight $k \ge 1$ and nebentypus $\chi$, and any
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$,
$$R_f(s) = L(2 s, \mathbf{1}_N) \sum_{n = 1}^{\infty} \frac{\|a_n(f)\|^2}{n^{s + k - 1}}.$$ -/
theorem rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries
    {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k) {χ : (ZMod N)ˣ →* ℂˣ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) {s : ℂ} (hs : 1 < s.re) :
    rankinSelbergContinuation f s =
      (1 : DirichletCharacter ℂ N).LFunction (2 * s) * normSqCoeffLSeries f s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      linarith
    · linarith [lt_mul_of_one_lt_right ha_pos hx, le_mul_of_one_le_right hb hy.le]
  have hdiff_lhs : DifferentiableOn ℂ (rankinSelbergContinuation f) U := fun z hz ↦
    (differentiableAt_rankinSelbergContinuation hk f (zero_lt_one.trans hz)
      (fun h1 ↦ by simp [U, h1] at hz)).differentiableWithinAt
  have hdiff_L : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 : DirichletCharacter ℂ N).LFunction (2 * z)) U := fun z hz ↦ by
    have hdiff_W : DifferentiableOn ℂ (1 : DirichletCharacter ℂ N).LFunction U :=
      ((LSeries_differentiableOn _).mono fun w hw ↦
        (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
          ZMod.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ N)
            (by simpa using hy)).trans_lt (EReal.coe_lt_coe_iff.mpr hw)).congr
        fun w hw ↦ DirichletCharacter.LFunction_eq_LSeries _ hw
    have h2z : 2 * z ∈ U := by
      simp only [U, Set.mem_ofPred_eq, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith [show 1 < z.re from hz]
    exact ((hdiff_W.differentiableAt (hU_open.mem_nhds h2z)).comp z
      (differentiableAt_id.const_mul 2)).differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 : DirichletCharacter ℂ N).LFunction (2 * z) * normSqCoeffLSeries f z) U :=
    hdiff_L.mul fun z hz ↦ (differentiableAt_normSqCoeffLSeries f hz).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), rankinSelbergContinuation f z =
      (1 : DirichletCharacter ℂ N).LFunction (2 * z) * normSqCoeffLSeries f z := by
    let u : ℕ → ℂ := fun m ↦ (((2 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
      · have hc := (Complex.continuous_ofReal.tendsto 2).comp
          (show Tendsto (fun m : ℕ ↦ (2 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 2) by
            simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rwa [Complex.ofReal_ofNat] at hc
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
        exact_mod_cast (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity] :
          (2 : ℝ) < (2 : ℝ) + 1 / ((m : ℝ) + 1)).ne'
    refine hu_tend.frequently ((Eventually.of_forall fun m : ℕ ↦ ?_).frequently)
    let σ : ℝ := (2 : ℝ) + 1 / ((m : ℝ) + 1)
    have hσ : 1 < σ := by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    have harch_ne := rankinSelbergArchFactor_ne_zero (s := (σ : ℂ)) hk
      (by simpa using zero_lt_one.trans hσ)
    change rankinSelbergContinuation f (σ : ℂ) =
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) * normSqCoeffLSeries f (σ : ℂ)
    rw [rankinSelbergContinuation_def, completedRankinSelberg_real_gt_one f hfχ hσ,
      mul_assoc, mul_comm (rankinSelbergArchFactor k (σ : ℂ)), mul_div_assoc,
      div_self harch_ne, mul_one]
  exact (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hdiff_rhs.analyticOnNhd hU_open) hU_conv.isPreconnected (by simp [U] : (2 : ℂ) ∈ U) hfreq hs

/-! ### The entire regularization -/

/-- Entire extension of $(s - 1) R_f(s)$ to all of $\mathbb{C}$, canceling the kinematic Mellin
pole at $s = 0$ against the simple zero of `Complex.Gamma⁻¹` via
$\frac{1}{s \Gamma(s)} = \frac{1}{\Gamma(s + 1)}$. -/
def entireRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
    (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ * ∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair f (N / d.1)
            (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
              (Nat.pos_of_mem_divisors d.2))).Λ₀ s + gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
          (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹)

/-- Definitional unfolding of `ModularForm.entireRankinSelbergReg`. -/
theorem entireRankinSelbergReg_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    entireRankinSelbergReg f s =
      (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
        (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ * ∑ d ∈ N.divisors.attach,
          (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
            (((s - 1) * (thetaWeakFEPair f (N / d.1)
                (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
                  (Nat.pos_of_mem_divisors d.2))).Λ₀ s + gamma0PeterssonSelf f) *
                (Complex.Gamma s)⁻¹ -
              (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹) := by
  unfold entireRankinSelbergReg
  rfl

/-- At the zero cusp form $f = 0$, `entireRankinSelbergReg 0 s = 0` identically. -/
@[simp]
theorem entireRankinSelbergReg_zero_cuspForm {N : ℕ} [NeZero N] {k : ℕ} (s : ℂ) :
    entireRankinSelbergReg (0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) s = 0 := by
  let zf : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) := 0
  have hpet0 : gamma0PeterssonSelf zf = 0 := by simp [zf, gamma0PeterssonSelf_def]
  have hΛ0 : ∀ (M : ℕ) (hM : 0 < M), (thetaWeakFEPair zf M hM).Λ₀ s = 0 := fun M hM ↦ by
    let P := thetaWeakFEPair zf M hM
    have hP_f : ∀ {t : ℝ}, 0 < t → P.f t = 0 := fun {t} ht ↦ by
      rw [thetaWeakFEPair_f, scaledLatticeThetaIntegral_of_pos zf hM ht]
      simp [zf]
    rw [WeakFEPair.Λ₀, mellin]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    rw [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_apply, Set.indicator_apply,
      hP_f ht, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, hpet0]
    simp
  rw [entireRankinSelbergReg_def]
  suffices hsum : (∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair zf (N / d.1) (divPos d.2)).Λ₀ s + gamma0PeterssonSelf zf) *
          (Complex.Gamma s)⁻¹ - (s - 1) * gamma0PeterssonSelf zf * (Complex.Gamma (s + 1))⁻¹)) =
      0 by
    change _ * _ = 0
    rw [hsum, mul_zero]
  exact Finset.sum_eq_zero fun d _ ↦ by simp [hΛ0 _ (divPos d.2), hpet0]

/-- `ModularForm.entireRankinSelbergReg f` is entire (`Differentiable ℂ`) on all of $\mathbb{C}$. -/
theorem differentiable_entireRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    Differentiable ℂ (entireRankinSelbergReg f) := by
  have hN : Differentiable ℂ fun s : ℂ ↦ (N : ℂ) ^ (-s) := by
    exact differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hπ : Differentiable ℂ fun s : ℂ ↦ (Real.pi : ℂ) ^ s :=
    differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h4π : Differentiable ℂ fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) := by
    rw [show (fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1)) =
      fun s : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (s + (k : ℂ) - 1) by
        push_cast
        rfl]
    exact ((differentiable_id.add_const _).sub_const _).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hGsk := Complex.differentiable_one_div_Gamma.comp
    ((differentiable_id.add_const (k : ℂ)).sub_const 1)
  have hGs := Complex.differentiable_one_div_Gamma
  have hGs1 := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  refine (((((differentiable_const _).mul hN).mul hπ).mul h4π).mul hGsk).mul
    (Differentiable.fun_sum fun d _ ↦ ?_)
  have hd : Differentiable ℂ fun s : ℂ ↦ (d.1 : ℂ) ^ (-s) := by
    exact differentiable_id.neg.const_cpow
      (.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.2).ne'))
  let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
  exact ((differentiable_const _).mul hd).mul
    (((((differentiable_id.sub_const 1).mul P.differentiable_Λ₀).add_const _).mul hGs).sub
      (((differentiable_id.sub_const 1).mul_const _).mul hGs1))

/-- Away from $\{0, 1\}$, `entireRankinSelbergReg f s` equals $(s - 1) R_f(s)$. -/
theorem entireRankinSelbergReg_eq_sub_one_mul {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    entireRankinSelbergReg f s = (s - 1) * rankinSelbergContinuation f s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [entireRankinSelbergReg_def, rankinSelbergContinuation_def, completedRankinSelberg_def,
    rankinSelbergArchFactor_def, div_eq_mul_inv]
  have hGs1 : (Complex.Gamma (s + 1))⁻¹ = s⁻¹ * (Complex.Gamma s)⁻¹ := by
    rw [Complex.Gamma_add_one s hs0, mul_inv]
  have hπ_inv : ((Real.pi : ℂ) ^ (-s))⁻¹ = (Real.pi : ℂ) ^ s := by rw [Complex.cpow_neg, inv_inv]
  have h4π_inv : ((4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)))⁻¹ =
      (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) := by rw [Complex.cpow_neg, inv_inv]
  simp only [mul_inv, hπ_inv, h4π_inv, hGs1]
  have hsum : (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ₀ s + gamma0PeterssonSelf f) *
          (Complex.Gamma s)⁻¹ - (s - 1) * gamma0PeterssonSelf f * (s⁻¹ * (Complex.Gamma s)⁻¹))) =
      (s - 1) * (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ s) * (Complex.Gamma s)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hΛ : P.Λ s = P.Λ₀ s - s⁻¹ * gamma0PeterssonSelf f -
        (1 / (1 - s)) * gamma0PeterssonSelf f := by
      simp [WeakFEPair.Λ, P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k,
        thetaWeakFEPair_ε, one_div]
    change (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * P.Λ₀ s + gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
          (s - 1) * gamma0PeterssonSelf f * (s⁻¹ * (Complex.Gamma s)⁻¹)) =
      (s - 1) * ((ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) * P.Λ s) *
        (Complex.Gamma s)⁻¹
    rw [hΛ]
    field_simp [hs0, h1s]
    ring
  rw [hsum]
  ring

end ModularForm

end

end
