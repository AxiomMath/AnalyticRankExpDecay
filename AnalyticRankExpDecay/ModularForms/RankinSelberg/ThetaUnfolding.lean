/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/Iwasawa/KatoCohortAssembly/RankinThetaUnfold.lean`.
-/

module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.Continuation
public import AnalyticRankExpDecay.ModularForms.RankinSelberg.StripParseval

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import Mathlib.Tactic.Lemma

/-!
# `Γ(N)` unfolding of scaled lattice-theta Mellin transforms

For a cusp form `f ∈ S_k(Γ₁(N), χ)` with `k ≥ 1` and a divisor `M ∣ N`, the Mellin transform `Λ` of
the weak functional-equation pair `thetaWeakFEPair f M` of `RankinSelberg/Continuation.lean` is
unfolded on `Re w > 1`: the lattice sum is parametrized by rays (`pslRayEquiv`), the rays are
grouped by cusp classes (`pslHInftyDecompEquiv`), and each class contributes a strip Parseval
integral of the slashed form `gammaSlashCusp f σ` (`stripN_lintegral_normSq_im_rpow`), weighted by
the Dirichlet series of the divisibility filter `rayFilterCoeff`
(`thetaWeakFEPair_Lambda_eq_complex_unfold`). The resulting bound on vertical lines is
`‖Λ(σ - it)‖ ≤ C ‖Γ(σ - it)‖ ‖Γ(σ + k - 1 - it)‖` for `σ > 1`
(`exists_norm_thetaWeakFEPair_Lambda_le`).

## Main results

* `rayFilterCoeff`: the indicator of `M / gcd(M, g) ∣ c`.
* `thetaWeakFEPair_Lambda_eq_complex_unfold`: the unfolding identity on `Re w > 1`.
* `exists_norm_thetaWeakFEPair_Lambda_le`: the Gamma-factorized bound on vertical lines.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

open ModularForm

open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace AnalyticRankExpDecay.ThetaRankinSelberg

@[expose] def rayFilterCoeff (M : ℕ) (c : ℤ) (g : ℕ) : ℂ :=
  if g ≠ 0 ∧ ((M / Nat.gcd M g : ℕ) : ℤ) ∣ c then 1 else 0

private lemma LSeriesSummable_rayFilterCoeff (M : ℕ) (c : ℤ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (rayFilterCoeff M c) w := by
  refine Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hw) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]
    exact inv_nonneg.mpr (Real.rpow_nonneg le_rfl _)
  · rw [LSeries.norm_term_eq, ite_eq_right hn, div_eq_mul_inv]
    have h1 : ‖rayFilterCoeff M c n‖ ≤ 1 := by
      dsimp only [rayFilterCoeff]
      split_ifs <;> simp
    simpa using mul_le_mul_of_nonneg_right h1
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))

private lemma thetaWeakFEPair_Lambda_eq_real_unfold {N : ℕ} [NeZero N] {k : ℕ}
    [Fintype (finiteQuotGammaN N ⧸ finiteHInftyGammaN N)]
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ)
    {M : ℕ} (hM : 0 < M) (hMN : M ∣ N) {σ : ℝ} (hσ : 1 < σ) :
    let idx : ℕ :=
      ((CongruenceSubgroup.Gamma N).withCenter.subgroupOf (Gamma0 N).withCenter).index
    (idx : ℂ) * (thetaWeakFEPair f M hM).Λ (σ : ℂ) =
      2 * (N : ℂ) * ((M : ℂ) / (Real.pi : ℂ)) ^ (σ : ℂ) *
        ((N : ℂ) / (4 * Real.pi : ℂ)) ^ ((σ : ℂ) + (k : ℂ) - 1) *
        Complex.Gamma (σ : ℂ) * Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1) *
        ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
          LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * (σ : ℂ)) *
          LSeries (fun n : ℕ ↦
            ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
            ((σ : ℂ) + (k : ℂ) - 1) := by
  intro idx
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hwc : (CongruenceSubgroup.Gamma N).withCenter ≤ (Gamma0 N).withCenter := fun g hg ↦ by
    obtain ⟨γ, hγ, h | h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hg
    · rw [h]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨γ, Gamma_le_Gamma0 N hγ, Or.inl rfl⟩
    · rw [h]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨γ, Gamma_le_Gamma0 N hγ, Or.inr rfl⟩
  have _ : ((CongruenceSubgroup.Gamma N).withCenter.subgroupOf (Gamma0 N).withCenter).FiniteIndex :=
    inferInstance
  let K : ℝ → ℍ → ℝ := fun t w ↦
    Complex.normSq (f w) * w.im ^ (k : ℤ) * (Real.latticeTheta t (natScaleH M hM w) - 1)
  have hK_nn : ∀ {t : ℝ}, 0 < t → ∀ w : ℍ, 0 ≤ K t w := fun {t} ht w ↦
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _))
      (sub_nonneg.mpr (Real.one_le_latticeTheta ht _))
  have hK_inv : ∀ {t : ℝ} {γ : SL(2, ℤ)}, γ ∈ (Gamma0 N).withCenter → ∀ w : ℍ,
      K t (γ • w) = K t w := by
    intro t γ hγ w
    obtain ⟨γ', hγ', rfl | rfl⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
    · dsimp only [K]
      rw [petersson_self_gamma0_smul f hfχ hγ' w,
        latticeTheta_natScaleH_gamma0_smul hM hMN hγ' t w]
    · have hneg : (-γ') • w = γ' • w := by
        rw [← UpperHalfPlane.pslMk_smul, mk_neg, UpperHalfPlane.pslMk_smul]
      dsimp only [K]
      rw [hneg, petersson_self_gamma0_smul f hfχ hγ' w,
        latticeTheta_natScaleH_gamma0_smul hM hMN hγ' t w]
  have hK_slash : ∀ (t : ℝ) (δ : SL(2, ℤ)) (τ : ℍ),
      Complex.normSq ((⇑f ∣[(k : ℤ)] δ) τ) * τ.im ^ (k : ℤ) *
        (Real.latticeTheta t (natScaleH M hM (δ • τ)) - 1) = K t (δ • τ) := fun t δ τ ↦ by
    have hpet := petersson_slash_SL (k : ℤ) (⇑f) (⇑f) δ τ
    rw [petersson_self_eq_ofReal, petersson_self_eq_ofReal] at hpet
    dsimp only [K]
    rw [Complex.ofReal_injective hpet]
  let gR : ℝ → ℝ := fun t ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
    ∫ τ in ModularGroup.fd, K t ((q.out)⁻¹ • τ)
  have hgR_eq : ∀ {t : ℝ}, 0 < t →
      scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f = (gR t : ℂ) := fun {t} ht ↦ by
    rw [scaledLatticeThetaIntegral_sub_eq_sum_setIntegral f hM ht]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ setIntegral_congr_fun
      ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_slash t (q.out)⁻¹ τ
  have hLambda_eq : (thetaWeakFEPair f M hM).Λ (σ : ℂ) =
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * gR t : ℝ) : ℂ) := by
    let P := thetaWeakFEPair f M hM
    have hm := P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])
    rw [← hm.2, mellin]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans integral_ofReal
    simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgR_eq ht, smul_eq_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
    rfl
  have hint_gR : IntegrableOn (fun t : ℝ ↦ (idx : ℝ) * (t ^ (σ - 1) * gR t)) (Ioi 0) volume := by
    let P := thetaWeakFEPair f M hM
    have hmc := (P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])).1
    exact Integrable.const_mul (IntegrableOn.congr_fun hmc.re (fun t (ht : 0 < t) ↦ by
      simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgR_eq ht, smul_eq_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
        ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]) measurableSet_Ioi) _
  have hidx_gR_eq : ∀ {t : ℝ}, 0 < t → 0 ≤ (idx : ℝ) * gR t ∧
      ENNReal.ofReal ((idx : ℝ) * gR t) =
        ∫⁻ w in gammaDomain N, ENNReal.ofReal (K t w) := fun {t} ht ↦ by
    have hcoset : (idx : ℝ) * gR t = ∑ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter,
        ∫ τ in ModularGroup.fd, K t ((q.out)⁻¹ • τ) := by
      let H := (CongruenceSubgroup.Gamma N).withCenter.subgroupOf (Gamma0 N).withCenter
      let _ : Fintype ((Gamma0 N).withCenter ⧸ H) := Fintype.ofFinite _
      let φ : (SL(2, ℤ) ⧸ (Gamma0 N).withCenter) × ((Gamma0 N).withCenter ⧸ H) →
          SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter :=
        fun p ↦ QuotientGroup.mk (p.1.out * (p.2.out : SL(2, ℤ)))
      have hφ_bij : Function.Bijective φ := by
        constructor
        · rintro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩ h
          have hmem : (q₁.out * (c₁.out : SL(2, ℤ)))⁻¹ * (q₂.out * (c₂.out : SL(2, ℤ))) ∈
              (CongruenceSubgroup.Gamma N).withCenter := QuotientGroup.eq.mp h
          have hq : q₁ = q₂ := by
            rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
            refine QuotientGroup.eq.mpr ?_
            have h0 := hwc hmem
            have h1 := ((Gamma0 N).withCenter.mul_mem c₁.out.2 h0)
            have h2 := ((Gamma0 N).withCenter.mul_mem h1 ((Gamma0 N).withCenter.inv_mem c₂.out.2))
            simpa [mul_assoc] using h2
          subst hq
          have hc : c₁ = c₂ := by
            rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂]
            refine QuotientGroup.eq.mpr ?_
            change ((c₁.out : SL(2, ℤ))⁻¹ * (c₂.out : SL(2, ℤ))) ∈
              (CongruenceSubgroup.Gamma N).withCenter
            simpa [mul_assoc] using hmem
          exact Prod.ext rfl hc
        · intro q
          let q₀ : SL(2, ℤ) ⧸ (Gamma0 N).withCenter := QuotientGroup.mk q.out
          have hq0 : q₀.out⁻¹ * q.out ∈ (Gamma0 N).withCenter :=
            QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
          let c : (Gamma0 N).withCenter ⧸ H := QuotientGroup.mk ⟨q₀.out⁻¹ * q.out, hq0⟩
          refine ⟨(q₀, c), ?_⟩
          dsimp only [φ]
          rw [← QuotientGroup.out_eq' q]
          refine QuotientGroup.eq.mpr ?_
          have hc := QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
          change ((c.out : SL(2, ℤ))⁻¹ * (q₀.out⁻¹ * q.out)) ∈
            (CongruenceSubgroup.Gamma N).withCenter at hc
          simpa [mul_assoc] using hc
      let e := Equiv.ofBijective φ hφ_bij
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (q₀ : SL(2, ℤ) ⧸ (Gamma0 N).withCenter) (c : (Gamma0 N).withCenter ⧸ H),
          (∫ τ in ModularGroup.fd, K t (((e (q₀, c)).out)⁻¹ • τ)) =
            ∫ τ in ModularGroup.fd, K t ((q₀.out)⁻¹ • τ) := fun q₀ c ↦ by
        let q := e (q₀, c)
        have hq_eq : (QuotientGroup.mk q.out : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter) =
            QuotientGroup.mk (q₀.out * (c.out : SL(2, ℤ))) := QuotientGroup.out_eq' q
        have hmem : q.out⁻¹ * q₀.out ∈ (Gamma0 N).withCenter := by
          have h1 := hwc (QuotientGroup.eq.mp hq_eq)
          have h2 := (Gamma0 N).withCenter.mul_mem h1 ((Gamma0 N).withCenter.inv_mem c.out.2)
          simpa [mul_assoc] using h2
        refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
        have hact : q.out⁻¹ • τ = (q.out⁻¹ * q₀.out) • (q₀.out⁻¹ • τ) := by
          rw [mul_smul, smul_inv_smul]
        rw [hact, hK_inv hmem]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      change (idx : ℝ) = (Fintype.card ((Gamma0 N).withCenter ⧸ H) : ℝ)
      rw [show idx = Fintype.card ((Gamma0 N).withCenter ⧸ H) from by
        dsimp only [idx, H]; rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]]
    have hnn : 0 ≤ (idx : ℝ) * gR t := by
      rw [hcoset]
      exact Finset.sum_nonneg fun q _ ↦
        setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn ht _
    refine ⟨hnn, ?_⟩
    rw [hcoset, ENNReal.ofReal_sum_of_nonneg fun q _ ↦
      setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn ht _]
    have hq_lint : ∀ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter,
        ENNReal.ofReal (∫ τ in ModularGroup.fd, K t ((q.out)⁻¹ • τ)) =
          ∫⁻ w in ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ), ENNReal.ofReal (K t w) :=
      fun q ↦ by
        have hint_q : IntegrableOn (fun τ : ℍ ↦ K t ((q.out)⁻¹ • τ)) ModularGroup.fd volume :=
          (integrableOn_coset_theta_sub_one f (q.out)⁻¹ hM ht).congr_fun
            (fun τ _ ↦ hK_slash t (q.out)⁻¹ τ) ModularGroup.isClosed_fd.measurableSet
        rw [ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun _ ↦ hK_nn ht _),
          setLIntegral_congr ModularGroup.fd_ae_eq_fdo,
          (measurePreserving_smul ((q.out : SL(2, ℤ)))⁻¹ (volume : Measure ℍ)).setLIntegral_comp_emb
            (measurableEmbedding_const_smul _) (fun w ↦ ENNReal.ofReal (K t w)) ModularGroup.fdo,
          Set.image_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hq_lint q,
      ← lintegral_biUnion_finset
        (s := (Finset.univ : Finset (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter)))
        ((ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter
          (CongruenceSubgroup.Gamma N)).set_pairwise _)
        (fun q _ ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet),
      show (⋃ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter)),
        ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) = gammaDomain N by
        rw [gammaDomain_def]; simp]
  let Ψ : (finiteQuotGammaN N ⧸ finiteHInftyGammaN N) → PNat → ℝ → ℍ → ℝ≥0∞ := fun r g t z ↦
    if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
      ENNReal.ofReal (2 * (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
        z.im ^ (k : ℤ) * Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t / ((M : ℝ) * z.im))))
    else 0
  have hΨ_cont : ∀ (r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N) (g : PNat),
      Continuous fun tz : ℝ × ℍ ↦
        2 * (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) tz.2) * tz.2.im ^ (k : ℤ) *
          Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * tz.1 / ((M : ℝ) * tz.2.im))) := fun r g ↦
    continuous_const.mul <|
      ((Complex.continuous_normSq.comp
        ((ModularFormClass.continuous (gammaSlashCusp f (cuspRepSL2 r))).comp continuous_snd)).mul
        ((UpperHalfPlane.continuous_im.comp continuous_snd).zpow₀ _ fun tz ↦
          Or.inl tz.2.im_ne_zero)).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).div
          (continuous_const.mul (UpperHalfPlane.continuous_im.comp continuous_snd)) fun tz ↦
            mul_ne_zero hM_pos.ne' tz.2.im_ne_zero))
  have hΨ_meas : ∀ r g,
      Measurable (fun tz : ℝ × ℍ ↦ ENNReal.ofReal (tz.1 ^ (σ - 1)) * Ψ r g tz.1 tz.2) :=
    fun r g ↦ by
      dsimp only [Ψ]
      split_ifs
      · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (ENNReal.measurable_ofReal.comp (hΨ_cont r g).measurable)
      · simp [measurable_const]
  have hΨ_meas_z : ∀ r g t, Measurable (Ψ r g t) := fun r g t ↦ by
    dsimp only [Ψ]
    split_ifs
    · exact ENNReal.measurable_ofReal.comp
        ((hΨ_cont r g).comp (continuous_const.prodMk continuous_id)).measurable
    · exact measurable_const
  have hunfold_t : ∀ {t : ℝ}, 0 < t → ENNReal.ofReal ((idx : ℝ) * gR t) =
      ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N, ∑' g : PNat,
        ∫⁻ z in openStrip N, Ψ r g t z := by
    intro t ht
    rw [(hidx_gR_eq ht).2]
    have htheta_tsum : ∀ w : ℍ,
        ENNReal.ofReal (Real.latticeTheta t (natScaleH M hM w) - 1) =
          ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N, ∑' g : PNat,
            if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
              ∑' c : gammaNProj N ⧸ hInftyGammaN N,
                ENNReal.ofReal (2 * Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t /
                  ((M : ℝ) * (((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) •
                    ((cuspRepSL2 r)⁻¹ • w)).im)))
            else 0 := fun w ↦ by
      let term : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦
        Real.exp (-Real.pi * t *
          Complex.normSq ((p.1.1 : ℂ) * (M : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / ((M : ℝ) * w.im))
      have hsum_term : Summable term :=
        ((Real.summable_latticeTheta_term ht (natScaleH M hM w)).comp_injective
          Subtype.val_injective).congr fun p ↦ by
          simp only [Function.comp_apply, term]
          rw [latticeTheta_term_eq, natScaleH_coe, natScaleH_im, ← mul_assoc]
      have hl_eq : Real.latticeTheta t (natScaleH M hM w) - 1 = ∑' p : {p : ℤ × ℤ // p ≠ 0},
          term p := by
        rw [latticeTheta_sub_one_eq_tsum_ne_zero ht]
        exact tsum_congr fun p ↦ by simp [term, natScaleH_coe, natScaleH_im, mul_assoc]
      rw [hl_eq, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ (Real.exp_pos _).le) hsum_term,
        ← (pslRayEquiv M hM).tsum_eq]
      let raw : Bool × PNat × (PSL(2, ℤ) ⧸ hInftyPSL) → ℝ≥0∞ := fun u ↦
        if ((M / Nat.gcd M u.2.1.1 : ℕ) : ℤ) ∣ (pslCosetRepSL2 u.2.2)⁻¹ 1 0 then
          ENNReal.ofReal (Real.exp (-Real.pi * (u.2.1.1 : ℝ) ^ 2 * t /
            ((M : ℝ) * ((u.2.2.out)⁻¹ • w).im)))
        else 0
      have hray_eq : ∀ u : PSLRay M,
          ENNReal.ofReal (term (pslRayEquiv M hM u)) = raw (u.neg, u.gcdVal, u.coset) := fun u ↦ by
        rcases u with ⟨b, g, x, hu⟩
        dsimp only [raw, term]
        simp only [hu, ↓reduceIte]
        let δ : SL(2, ℤ) := (pslCosetRepSL2 x)⁻¹
        have hmulM := Int.ediv_mul_cancel (dvd_mul_row_of_ray ⟨b, g, x, hu⟩)
        have hsgn_sq : Complex.normSq (sgnInt b g.1 : ℂ) = (g.1 : ℝ) ^ 2 := by
          cases b <;> simp [Complex.normSq_neg, Complex.normSq_natCast, sq]
        have hden_ne : Complex.normSq (denom δ w) ≠ 0 := by
          have him := (δ • w).im_pos
          rw [ModularGroup.im_smul_eq_div_normSq] at him
          exact fun h0 ↦ by simp [h0] at him
        have hxout_im : ((x.out)⁻¹ • w).im = (δ • w).im := by
          rw [← pslCosetRepSL2_mk x, ← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul]
        have hnsq : Complex.normSq
            (((sgnInt b g.1 * δ 1 0 / (M : ℤ) : ℤ) : ℂ) * (M : ℂ) * (w : ℂ) +
              ((sgnInt b g.1 * δ 1 1 : ℤ) : ℂ)) =
            (g.1 : ℝ) ^ 2 * (w.im / ((x.out)⁻¹ • w).im) := by
          have hMcast : ((sgnInt b g.1 * δ 1 0 / (M : ℤ) : ℤ) : ℂ) * (M : ℂ) =
              ((sgnInt b g.1 * δ 1 0 : ℤ) : ℂ) := by exact_mod_cast hmulM
          rw [hMcast, show ((sgnInt b g.1 * δ 1 0 : ℤ) : ℂ) * (w : ℂ) +
              ((sgnInt b g.1 * δ 1 1 : ℤ) : ℂ) = (sgnInt b g.1 : ℂ) * denom δ w by
            simp [denom]; ring, Complex.normSq_mul, hsgn_sq, hxout_im,
            ModularGroup.im_smul_eq_div_normSq]
          field_simp [hden_ne, w.im_ne_zero]
        change ENNReal.ofReal (Real.exp (-Real.pi * t *
          Complex.normSq (((sgnInt b g.1 * δ 1 0 / (M : ℤ) : ℤ) : ℂ) * (M : ℂ) * (w : ℂ) +
            ((sgnInt b g.1 * δ 1 1 : ℤ) : ℂ)) / ((M : ℝ) * w.im))) = _
        rw [hnsq]
        congr 2
        field_simp [hM_pos.ne', w.im_ne_zero, UpperHalfPlane.im_ne_zero _]
      have hray_inj : Function.Injective (fun u : PSLRay M ↦ (u.neg, u.gcdVal, u.coset)) := by
        rintro ⟨b₁, g₁, x₁, _⟩ ⟨b₂, g₂, x₂, _⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      have hray_supp : Function.support raw ⊆
          Set.range (fun u : PSLRay M ↦ (u.neg, u.gcdVal, u.coset)) := by
        rintro ⟨b, g, x⟩ hne
        dsimp only [Function.mem_support, raw] at hne
        by_contra hnot
        apply hne
        dsimp only
        split_ifs with h
        · exact False.elim (hnot ⟨⟨b, g, x, h⟩, rfl⟩)
        · rfl
      rw [tsum_congr hray_eq, hray_inj.tsum_eq hray_supp, tsum_prod', tsum_bool]
      have hbool : ∀ gx : PNat × (PSL(2, ℤ) ⧸ hInftyPSL),
          raw (false, gx) = raw (true, gx) := fun _ ↦ rfl
      simp_rw [hbool, ← two_mul]
      rw [tsum_prod', tsum_comm]
      rw [← (pslHInftyDecompEquiv N).tsum_eq, tsum_prod', tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      by_cases hdvd : ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0
      · simp only [hdvd, ↓reduceIte]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun c ↦ ?_
        dsimp only [raw]
        have hdvd' := (ray_dvd_iff_cuspRep hMN g.1 r c).mpr hdvd
        simp only [hdvd', ↓reduceIte, decomp_inv_im_eq r c w,
          ENNReal.ofReal_mul zero_le_two, show ENNReal.ofReal 2 = 2 by simp]
      · simp only [hdvd, ↓reduceIte]
        rw [mul_eq_zero]
        right
        exact tsum_eq_zero_iff.mpr fun c ↦ by
          dsimp only [raw]
          have hnd : ¬ ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣
              (pslCosetRepSL2 (pslHInftyDecompEquiv N (r, c)))⁻¹ 1 0 :=
            mt (ray_dvd_iff_cuspRep hMN g.1 r c).mp hdvd
          simp only [hnd, ↓reduceIte]
    have hpt : ∀ w : ℍ, ENNReal.ofReal (K t w) =
        ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N, ∑' g : PNat,
          ∑' c : gammaNProj N ⧸ hInftyGammaN N,
            Ψ r g t ((((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w))) := by
      intro w
      dsimp only [K]
      rw [ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        htheta_tsum w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      by_cases hdvd : ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0
      · simp only [hdvd, ↓reduceIte]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun c ↦ ?_
        dsimp only [Ψ]
        simp only [hdvd, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _))]
        congr 1
        have hcout_inv : (((c.out : gammaNProj N)⁻¹ : gammaNProj N) : PSL(2, ℤ)) ∈ gammaNProj N :=
          ((c.out : gammaNProj N)⁻¹ : gammaNProj N).2
        obtain ⟨γN, hγN, hγN_mk⟩ := Subgroup.mem_map.mp hcout_inv
        have hact : (((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w)) =
            γN • ((cuspRepSL2 r)⁻¹ • w) := by
          change (((c.out : gammaNProj N)⁻¹ : gammaNProj N) : PSL(2, ℤ)) • _ = _
          rw [← hγN_mk]
          change (QuotientGroup.mk γN : PSL(2, ℤ)) • _ = _
          exact UpperHalfPlane.pslMk_smul γN ((cuspRepSL2 r)⁻¹ • w)
        have hpet1 : Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r))
            (γN • ((cuspRepSL2 r)⁻¹ • w))) * (γN • ((cuspRepSL2 r)⁻¹ • w)).im ^ (k : ℤ) =
            Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) ((cuspRepSL2 r)⁻¹ • w)) *
              ((cuspRepSL2 r)⁻¹ • w).im ^ (k : ℤ) := by
          have hslash := SlashInvariantFormClass.slash_action_eq (gammaSlashCusp f (cuspRepSL2 r))
            (mapGL ℝ γN) (Subgroup.mem_map_of_mem (mapGL ℝ) hγN)
          change ⇑(gammaSlashCusp f (cuspRepSL2 r)) ∣[(k : ℤ)] γN = _ at hslash
          have h := petersson_slash_SL (k : ℤ) (⇑(gammaSlashCusp f (cuspRepSL2 r)))
            (⇑(gammaSlashCusp f (cuspRepSL2 r))) γN ((cuspRepSL2 r)⁻¹ • w)
          rw [hslash, petersson_self_eq_ofReal, petersson_self_eq_ofReal] at h
          exact (Complex.ofReal_injective h).symm
        have hpet2 : Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) ((cuspRepSL2 r)⁻¹ • w)) *
            ((cuspRepSL2 r)⁻¹ • w).im ^ (k : ℤ) = Complex.normSq (f w) * w.im ^ (k : ℤ) := by
          rw [coe_gammaSlashCusp]
          have h := petersson_slash_SL (k : ℤ) (⇑f) (⇑f) (cuspRepSL2 r) ((cuspRepSL2 r)⁻¹ • w)
          rw [smul_inv_smul, petersson_self_eq_ofReal, petersson_self_eq_ofReal] at h
          exact Complex.ofReal_injective h
        rw [hact, hpet1, hpet2]
        ring
      · simp only [hdvd, ↓reduceIte, mul_zero]
        symm
        exact tsum_eq_zero_iff.mpr fun _ ↦ by dsimp only [Ψ]; simp only [hdvd, ↓reduceIte]
    simp_rw [hpt]
    have hmeas_rgc : ∀ r g (c : gammaNProj N ⧸ hInftyGammaN N), Measurable fun w : ℍ ↦
        Ψ r g t ((((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w))) :=
      fun r g c ↦ (hΨ_meas_z r g t).comp
        ((measurable_const_smul _).comp (measurable_const_smul _))
    rw [lintegral_finsetSum _ fun r _ ↦
      Measurable.tsum fun g ↦ Measurable.tsum fun c ↦ hmeas_rgc r g c]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lintegral_tsum fun g ↦ (Measurable.tsum fun c ↦ hmeas_rgc r g c).aemeasurable]
    refine tsum_congr fun g ↦ ?_
    rw [lintegral_tsum fun c ↦ (hmeas_rgc r g c).aemeasurable]
    let hFD_N : IsFundamentalDomain (gammaNProj N) (gammaDomain N) (volume : Measure ℍ) :=
      ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter
        (CongruenceSubgroup.Gamma N)
    let σinv : PSL(2, ℤ) := (QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ))⁻¹
    let Dr : Set ℍ := σinv • gammaDomain N
    have hFD_r : IsFundamentalDomain (gammaNProj N) Dr (volume : Measure ℍ) :=
      isFundamentalDomain_smul_normal (normal_gammaNProj N) hFD_N σinv
    have hDr_eq : Dr = (cuspRepSL2 r)⁻¹ • gammaDomain N := by
      dsimp only [Dr, σinv]
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, inv_inv,
        UpperHalfPlane.pslMk_smul]
    have hc_emb : ∀ c : gammaNProj N ⧸ hInftyGammaN N,
        ∫⁻ w in gammaDomain N,
            Ψ r g t ((((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w))) =
          ∫⁻ z in ((c.out : gammaNProj N))⁻¹ • Dr, Ψ r g t z := fun c ↦ by
      have h1 : ∫⁻ w in gammaDomain N,
            Ψ r g t ((((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w))) =
          ∫⁻ u in Dr, Ψ r g t (((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • u) := by
        rw [hDr_eq, (measurePreserving_smul (cuspRepSL2 r)⁻¹
          (volume : Measure ℍ)).setLIntegral_comp_emb (measurableEmbedding_const_smul _)
          (fun u ↦ Ψ r g t (((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • u)) (gammaDomain N),
          Set.image_smul]
      rw [h1]
      change ∫⁻ u in Dr, Ψ r g t (((c.out : gammaNProj N)⁻¹ : gammaNProj N) • u) = _
      rw [(measurePreserving_smul ((c.out : gammaNProj N))⁻¹
        (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (Ψ r g t) Dr, Set.image_smul]
    simp_rw [hc_emb]
    have haedisj : Pairwise fun c₁ c₂ : gammaNProj N ⧸ hInftyGammaN N ↦
        AEDisjoint (volume : Measure ℍ)
        (((c₁.out : gammaNProj N))⁻¹ • Dr) (((c₂.out : gammaNProj N))⁻¹ • Dr) :=
      fun c₁ c₂ hne ↦ hFD_r.aedisjoint fun hinv ↦ hne <| by
        rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, inv_injective hinv]
    rw [← lintegral_iUnion₀ (fun c ↦ hFD_r.nullMeasurableSet.smul _) haedisj]
    refine (hFD_r.subgroup_iUnion_out_inv_smul (hInftyGammaN N)).setLIntegral_eq
      (isFundamentalDomain_openStrip N) (Ψ r g t) fun h z ↦ ?_
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp ((mem_hInftyGammaN_iff h.1).mp h.2)
    change Ψ r g t ((((h : gammaNProj N) : PSL(2, ℤ)) • z)) = Ψ r g t z
    rw [← hq, tGammaNProj_zpow_smul]
    let A : SL(2, ℤ) := ModularGroup.T ^ ((N : ℤ) * q)
    have hA_mem : A ∈ CongruenceSubgroup.Gamma N := by
      rw [Gamma_mem]
      have h00 : (A : SL(2, ℤ)) 0 0 = 1 := by simp [A, ModularGroup.coe_T_zpow]
      have h01 : (A : SL(2, ℤ)) 0 1 = (N : ℤ) * q := by simp [A, ModularGroup.coe_T_zpow]
      have h10 : (A : SL(2, ℤ)) 1 0 = 0 := by simp [A, ModularGroup.coe_T_zpow]
      have h11 : (A : SL(2, ℤ)) 1 1 = 1 := by simp [A, ModularGroup.coe_T_zpow]
      rw [h00, h01, h10, h11]; simp
    have hg_per : (gammaSlashCusp f (cuspRepSL2 r)) ((((N : ℤ) * q : ℤ) : ℝ) +ᵥ z) =
        (gammaSlashCusp f (cuspRepSL2 r)) z := by
      have hslash := SlashInvariantFormClass.slash_action_eq (gammaSlashCusp f (cuspRepSL2 r))
        (mapGL ℝ A) (Subgroup.mem_map_of_mem (mapGL ℝ) hA_mem)
      change ⇑(gammaSlashCusp f (cuspRepSL2 r)) ∣[(k : ℤ)] A = _ at hslash
      have h1 := congrFun hslash z
      have hsm : A • z = (((N : ℤ) * q : ℤ) : ℝ) +ᵥ z := by
        rw [← UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
          TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
      have hdenom : denom (A : GL (Fin 2) ℝ) z = 1 := by
        change denom (mapGL ℝ A) z = 1
        rw [UpperHalfPlane.denom, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
        have h10 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp [A, ModularGroup.coe_T_zpow]
        have h11 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [A, ModularGroup.coe_T_zpow]
        simp [h10, h11]
      rw [ModularForm.SL_slash_apply, hsm, hdenom, one_zpow, mul_one] at h1
      exact h1
    dsimp only [Ψ]
    rw [UpperHalfPlane.vadd_im, hg_per]
  have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (idx : ℝ) * (t ^ (σ - 1) * gR t) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hrw : (idx : ℝ) * (t ^ (σ - 1) * gR t) = t ^ (σ - 1) * ((idx : ℝ) * gR t) := by ring
      rw [hrw]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (hidx_gR_eq ht).1
  have _hG1 := Real.Gamma_pos_of_pos hσ_pos
  have hG2 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < σ + (k : ℝ) - 1)
  let Rsum : ℝ := ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
    (∑' g : PNat, if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
        (g.1 : ℝ) ^ (-(2 * σ)) else 0) *
      (∑' n : ℕ, ‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 *
        (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))
  have hlint_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (idx : ℝ) * (t ^ (σ - 1) * gR t)) =
      ENNReal.ofReal (2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
        ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
        Real.Gamma σ * Real.Gamma (σ + (k : ℝ) - 1) * Rsum) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_gR
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        change 0 ≤ (idx : ℝ) * (t ^ (σ - 1) * gR t)
        have hrw : (idx : ℝ) * (t ^ (σ - 1) * gR t) = t ^ (σ - 1) * ((idx : ℝ) * gR t) := by ring
        rw [hrw]
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (hidx_gR_eq ht).1),
      setLIntegral_congr_fun (g := fun t ↦ ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
        ∑' g : PNat, ∫⁻ z in openStrip N, ENNReal.ofReal (t ^ (σ - 1)) * Ψ r g t z)
        measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [show (idx : ℝ) * (t ^ (σ - 1) * gR t) = t ^ (σ - 1) * ((idx : ℝ) * gR t) by ring,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hunfold_t ht, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun g ↦
            (lintegral_const_mul (ENNReal.ofReal (t ^ (σ - 1))) (hΨ_meas_z r g t)).symm,
      lintegral_finsetSum _ fun r _ ↦
        Measurable.tsum fun g ↦ (hΨ_meas r g).lintegral_prod_right']
    have hr_eval : ∀ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
        (∫⁻ t in Ioi (0 : ℝ), ∑' g : PNat, ∫⁻ z in openStrip N,
          ENNReal.ofReal (t ^ (σ - 1)) * Ψ r g t z) =
        ENNReal.ofReal ((2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
          ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
          Real.Gamma σ * Real.Gamma (σ + (k : ℝ) - 1)) *
          ((∑' g : PNat, if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
              (g.1 : ℝ) ^ (-(2 * σ)) else 0) *
            (∑' n : ℕ, ‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 *
              (n : ℝ) ^ (-(σ + (k : ℝ) - 1))))) := fun r ↦ by
      rw [lintegral_tsum fun g ↦ (hΨ_meas r g).lintegral_prod_right'.aemeasurable]
      have hg_eval : ∀ g : PNat,
          (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in openStrip N, ENNReal.ofReal (t ^ (σ - 1)) * Ψ r g t z) =
          ENNReal.ofReal ((2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
            ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
            Real.Gamma σ * Real.Gamma (σ + (k : ℝ) - 1)) *
            ((if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
                (g.1 : ℝ) ^ (-(2 * σ)) else 0) *
              (∑' n : ℕ, ‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 *
                (n : ℝ) ^ (-(σ + (k : ℝ) - 1))))) := fun g ↦ by
        by_cases hdvd : ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0
        · simp only [hdvd, ↓reduceIte]
          rw [lintegral_lintegral_swap (hΨ_meas r g).aemeasurable]
          have hz_eval : ∀ z : ℍ,
              (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1)) * Ψ r g t z) =
              ENNReal.ofReal (2 * ((M : ℝ) / Real.pi) ^ σ * Real.Gamma σ *
                (g.1 : ℝ) ^ (-(2 * σ))) *
                ENNReal.ofReal (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
                  z.im ^ (σ + (k : ℝ))) := fun z ↦ by
            let rr : ℝ := Real.pi * (g.1 : ℝ) ^ 2 / ((M : ℝ) * z.im)
            have hg_pos : 0 < (g.1 : ℝ) := Nat.cast_pos.mpr g.2
            have hrr_pos : 0 < rr := by positivity
            have h2_nn : 0 ≤ 2 * (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
                z.im ^ (k : ℤ)) :=
              mul_nonneg zero_le_two
                (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _))
            have hmeas_t :
                Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (σ - 1) * Real.exp (-(rr * x))) :=
              ENNReal.measurable_ofReal.comp
                ((measurable_id.pow_const _).mul
                  (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))
            rw [setLIntegral_congr_fun (g := fun t ↦
                  ENNReal.ofReal (2 * (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
                    z.im ^ (k : ℤ))) * ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(rr * t))))
                measurableSet_Ioi fun t (ht : 0 < t) ↦ by
                  dsimp only [Ψ, rr]
                  simp only [hdvd, ↓reduceIte]
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
                    ← ENNReal.ofReal_mul h2_nn]
                  congr 1
                  rw [show -Real.pi * (g.1 : ℝ) ^ 2 * t / ((M : ℝ) * z.im) =
                    -(Real.pi * (g.1 : ℝ) ^ 2 / ((M : ℝ) * z.im) * t) by ring]
                  ring,
              lintegral_const_mul _ hmeas_t,
              lintegral_ofReal_rpow_mul_exp_neg hσ_pos hrr_pos,
              ← ENNReal.ofReal_mul h2_nn, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1rr : rr ^ (-σ) =
                ((M : ℝ) / Real.pi) ^ σ * z.im ^ σ * (g.1 : ℝ) ^ (-(2 * σ)) := by
              rw [Real.rpow_neg hrr_pos.le, ← Real.inv_rpow hrr_pos.le,
                show rr⁻¹ = ((M : ℝ) / Real.pi) * z.im * ((g.1 : ℝ) ^ 2)⁻¹ by
                  dsimp only [rr]
                  field_simp [Real.pi_ne_zero, hg_pos.ne', hM_pos.ne', z.im_ne_zero],
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) z.im_pos.le,
                Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (g.1 : ℝ) 2,
                ← Real.rpow_mul hg_pos.le, ← Real.rpow_neg hg_pos.le]
              push_cast; ring
            rw [show 2 * (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) * z.im ^ (k : ℤ)) *
                (rr ^ (-σ) * Real.Gamma σ) =
                2 * rr ^ (-σ) * Real.Gamma σ *
                  Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) * z.im ^ (k : ℤ) by ring,
              h1rr,
              show 2 * (((M : ℝ) / Real.pi) ^ σ * z.im ^ σ * (g.1 : ℝ) ^ (-(2 * σ))) *
                  Real.Gamma σ * Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
                  z.im ^ (k : ℤ) =
                2 * ((M : ℝ) / Real.pi) ^ σ * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ)) *
                  (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) *
                    (z.im ^ (k : ℤ) * z.im ^ σ)) by ring,
              ← Real.rpow_intCast z.im (k : ℤ), Int.cast_natCast, ← Real.rpow_add z.im_pos,
              add_comm]
          simp_rw [hz_eval]
          have hmeas_z : Measurable (fun z : ℍ ↦ ENNReal.ofReal
              (Complex.normSq ((gammaSlashCusp f (cuspRepSL2 r)) z) * z.im ^ (σ + (k : ℝ)))) :=
            ENNReal.measurable_ofReal.comp
              ((Complex.continuous_normSq.comp
                (ModularFormClass.continuous (gammaSlashCusp f (cuspRepSL2 r)))).mul
                (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
          rw [lintegral_const_mul _ hmeas_z,
            stripN_lintegral_normSq_im_rpow (gammaSlashCusp f (cuspRepSL2 r)) hσ,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4pi : (4 * Real.pi / (N : ℝ)) ^ (-(σ + (k : ℝ) - 1)) =
              ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          rw [h4pi]; ring
        · simp only [hdvd, ↓reduceIte, zero_mul, mul_zero, ENNReal.ofReal_zero, Ψ]
          simp
      rw [tsum_congr hg_eval]
      have hsum_g : Summable fun g : PNat ↦
          if ((M / Nat.gcd M g.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
            (g.1 : ℝ) ^ (-(2 * σ)) else 0 := by
        have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * σ))⁻¹ :=
          Real.summable_nat_rpow_inv.mpr (by linarith)
        refine Summable.of_nonneg_of_le (fun g ↦ by split_ifs <;> positivity)
          (fun g ↦ by
            change (if _ then _ else _) ≤ ((g.1 : ℝ) ^ (2 * σ))⁻¹
            split_ifs
            · rw [Real.rpow_neg (Nat.cast_nonneg _)]
            · positivity)
          (hp.comp_injective PNat.coe_injective)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity)
        ((hsum_g.mul_right _).mul_left _), tsum_mul_left, tsum_mul_right]
    rw [Finset.sum_congr rfl fun r _ ↦ hr_eval r,
      ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg (by positivity)
        (mul_nonneg (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
          (tsum_nonneg fun _ ↦ by positivity)),
      ← Finset.mul_sum]
  have hrhs_nn : 0 ≤ 2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
      ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
      Real.Gamma σ * Real.Gamma (σ + (k : ℝ) - 1) * Rsum :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
        (tsum_nonneg fun _ ↦ by positivity))
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint_eq
  have hCast_eq : (idx : ℂ) * (thetaWeakFEPair f M hM).Λ (σ : ℂ) =
      (((∫ t in Ioi (0 : ℝ), (idx : ℝ) * (t ^ (σ - 1) * gR t) : ℝ) : ℂ)) := by
    rw [hLambda_eq, MeasureTheory.integral_const_mul]
    push_cast; rfl
  rw [hCast_eq, hreal_eq]
  have hMpi_eq : ((((M : ℝ) / Real.pi) ^ σ : ℝ) : ℂ) = ((M : ℂ) / (Real.pi : ℂ)) ^ (σ : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hN4pi_eq : ((((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) : ℝ) : ℂ) =
      ((N : ℂ) / (4 * Real.pi : ℂ)) ^ ((σ : ℂ) + (k : ℂ) - 1) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hRsum_eq : (Rsum : ℂ) = ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
      LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * (σ : ℂ)) *
      LSeries (fun n : ℕ ↦
        ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
        ((σ : ℂ) + (k : ℂ) - 1) := by
    dsimp only [Rsum]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_mul]
    congr 1
    · rw [LSeries, Complex.ofReal_tsum]
      have hite_push : (∑' x : PNat, ((if ((M / Nat.gcd M x.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
          (x.1 : ℝ) ^ (-(2 * σ)) else 0 : ℝ) : ℂ)) =
          ∑' x : ↑{n : ℕ | 0 < n},
            if ((M / Nat.gcd M x.1 : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
              (((x.1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) else 0 :=
        tsum_congr fun x ↦ by split_ifs <;> simp
      rw [hite_push, tsum_subtype {n : ℕ | 0 < n} (fun n : ℕ ↦
        if ((M / Nat.gcd M n : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 then
          (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) else 0)]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        rw [Set.indicator_of_mem (s := {n : ℕ | 0 < n}) hn_pos, LSeries.term_of_ne_zero hn,
          rayFilterCoeff]
        by_cases hdvd : ((M / Nat.gcd M n : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0
        · simp only [hdvd, hn, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          rw [one_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          push_cast; rw [Complex.cpow_neg]
        · simp only [hdvd, and_false, ↓reduceIte, zero_div]
    · have hNper : (N : ℝ) ∈ ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictPeriods := by
        have h := ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
        rwa [CongruenceSubgroup.strictWidthInfty_Gamma] at h
      have hcoeff0 := CuspFormClass.qExpansion_coeff_zero
        (gammaSlashCusp f (cuspRepSL2 r)) hN_pos hNper
      rw [LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hcoeff0]
      · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
          Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
        push_cast; rw [Complex.cpow_neg]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    ← Complex.Gamma_ofReal]
  rw [hMpi_eq, hN4pi_eq, hRsum_eq,
    show ((σ + (k : ℝ) - 1 : ℝ) : ℂ) = (σ : ℂ) + (k : ℂ) - 1 by push_cast; rfl]

lemma thetaWeakFEPair_Lambda_eq_complex_unfold {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    [Fintype (finiteQuotGammaN N ⧸ finiteHInftyGammaN N)]
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ)
    {M : ℕ} (hM : 0 < M) (hMN : M ∣ N) {w : ℂ} (hw : 1 < w.re) :
    let idx : ℕ :=
      ((CongruenceSubgroup.Gamma N).withCenter.subgroupOf (Gamma0 N).withCenter).index
    (idx : ℂ) * (thetaWeakFEPair f M hM).Λ w =
      2 * (N : ℂ) * ((M : ℂ) / (Real.pi : ℂ)) ^ w *
        ((N : ℂ) / (4 * Real.pi : ℂ)) ^ (w + (k : ℂ) - 1) *
        Complex.Gamma w * Complex.Gamma (w + (k : ℂ) - 1) *
        ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
          LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * w) *
          LSeries (fun n : ℕ ↦
            ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
            (w + (k : ℂ) - 1) := by
  intro idx
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith
    · linarith [lt_mul_of_one_lt_right ha_pos hx, le_mul_of_one_le_right hb hy.le]
  let LHS : ℂ → ℂ := fun z ↦ (idx : ℂ) * (thetaWeakFEPair f M hM).Λ z
  let RHS : ℂ → ℂ := fun z ↦
    2 * (N : ℂ) * ((M : ℂ) / (Real.pi : ℂ)) ^ z *
      ((N : ℂ) / (4 * Real.pi : ℂ)) ^ (z + (k : ℂ) - 1) *
      Complex.Gamma z * Complex.Gamma (z + (k : ℂ) - 1) *
      ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
        LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * z) *
        LSeries (fun n : ℕ ↦
          ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
          (z + (k : ℂ) - 1)
  have hdiff_lhs : DifferentiableOn ℂ LHS U := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by simp [U, h] at hz; linarith
    have hz1 : z ≠ (((thetaWeakFEPair f M hM).k : ℝ) : ℂ) := by
      rw [thetaWeakFEPair_k]
      intro h
      simp [U, h] at hz
    exact ((differentiableAt_const _).mul
      ((thetaWeakFEPair f M hM).differentiableAt_Λ (Or.inl hz0) (Or.inl hz1)))
      |>.differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ RHS U := fun z hz ↦ by
    have hz_pos : 0 < z.re := zero_lt_one.trans hz
    have hzk_pos : 0 < (z + (k : ℂ) - 1).re := by
      simp only [sub_re, add_re, natCast_re, one_re]
      linarith [show (1 : ℝ) ≤ (k : ℝ) from mod_cast hk]
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((M : ℂ) / (Real.pi : ℂ)) ^ s) z := by
      have hpos : (0 : ℝ) < (M : ℝ) / Real.pi := div_pos (Nat.cast_pos.mpr hM) Real.pi_pos
      have hd := (differentiable_id.const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt (x := z)
      dsimp only [id_eq] at hd
      have heq : (fun s : ℂ ↦ (((M : ℝ) / Real.pi : ℝ) : ℂ) ^ s) =
          fun s : ℂ ↦ ((M : ℂ) / (Real.pi : ℂ)) ^ s := funext fun s ↦ by push_cast; rfl
      rwa [heq] at hd
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ ((N : ℂ) / (4 * Real.pi : ℂ)) ^ (s + (k : ℂ) - 1))
        z := by
      have hpos : (0 : ℝ) < (N : ℝ) / (4 * Real.pi) :=
        div_pos (Nat.cast_pos.mpr (NeZero.pos N)) (by positivity)
      have hd := (((differentiable_id.add_const (k : ℂ)).sub_const 1).const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt (x := z)
      dsimp only [id_eq] at hd
      have heq : (fun s : ℂ ↦ (((N : ℝ) / (4 * Real.pi) : ℝ) : ℂ) ^ (s + (k : ℂ) - 1)) =
          fun s : ℂ ↦ ((N : ℂ) / (4 * Real.pi : ℂ)) ^ (s + (k : ℂ) - 1) :=
        funext fun s ↦ by push_cast; rfl
      rwa [heq] at hd
    have hG1 : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + (k : ℂ) - 1)) z :=
      (Complex.differentiableAt_Gamma (z + (k : ℂ) - 1) fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
        ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
    have hsum : DifferentiableAt ℂ (fun s : ℂ ↦ ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
        LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * s) *
        LSeries (fun n : ℕ ↦
          ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
          (s + (k : ℂ) - 1)) z := by
      refine DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.mul ?_ ?_
      · have hopen1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have habs : LSeries.abscissaOfAbsConv (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) ≤ 1 :=
          LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
            LSeriesSummable_rayFilterCoeff M _ (by simpa using hy)
        have hd1 : DifferentiableOn ℂ (LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)))
            {s : ℂ | 1 < s.re} :=
          (LSeries_differentiableOn _).mono fun s hs ↦
            habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
        have h2z : 1 < (2 * z).re := by
          simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
          linarith [show 1 < z.re from hz]
        exact (hd1.differentiableAt (hopen1.mem_nhds h2z)).comp z (differentiableAt_id.const_mul 2)
      · have hopenk : IsOpen {s : ℂ | (k : ℝ) < s.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦
            ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ)) ≤
            ((k : ℝ) : EReal) :=
          LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
            LSeriesSummable_norm_sq_gamma_cusp _ (by simpa using hy)
        have hd2 : DifferentiableOn ℂ (LSeries fun n : ℕ ↦
            ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
            {s : ℂ | (k : ℝ) < s.re} :=
          (LSeries_differentiableOn _).mono fun s hs ↦
            habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
        have hmem : (k : ℝ) < (z + (k : ℂ) - 1).re := by
          simp only [sub_re, add_re, natCast_re, one_re]; linarith [show 1 < z.re from hz]
        exact (hd2.differentiableAt (hopenk.mem_nhds hmem)).comp z
          ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
    exact (((((differentiableAt_const _).mul h1).mul h2).mul hG1).mul hG2).mul hsum
      |>.differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LHS z = RHS z := by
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
    exact thetaWeakFEPair_Lambda_eq_real_unfold f hfχ hM hMN
      (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  exact (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hdiff_rhs.analyticOnNhd hU_open) hU_conv.isPreconnected (by simp [U] : (2 : ℂ) ∈ U) hfreq hw

/-- **Vertical-line Gamma-factorized upper bound for `thetaWeakFEPair`**: for any cusp form
$f \in S_k(\Gamma_1(N), \chi)$ ($k \ge 1$), any positive divisor $M \mid N$, and any abscissa
$\sigma > 1$, there exists $C > 0$ such that for all $t \in \mathbb{R}$,
$$\|P_M.\Lambda(\sigma - i t)\| \le C \, \|\Gamma(\sigma - i t)\| \,
  \|\Gamma(\sigma + k - 1 - i t)\|.$$ -/
theorem exists_norm_thetaWeakFEPair_Lambda_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ)
    {M : ℕ} (hM : 0 < M) (hMN : M ∣ N) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖(thetaWeakFEPair f M hM).Λ ((σ : ℂ) - (t : ℂ) * Complex.I)‖ ≤
        C * ‖Complex.Gamma ((σ : ℂ) - (t : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := by
  let _ : Finite (finiteQuotGammaN N) := finite_finiteQuotGammaN N
  let _ : Fintype (finiteQuotGammaN N ⧸ finiteHInftyGammaN N) := Fintype.ofFinite _
  let H : Subgroup (Gamma0 N).withCenter :=
    (CongruenceSubgroup.Gamma N).withCenter.subgroupOf (Gamma0 N).withCenter
  have _ : H.FiniteIndex := inferInstance
  let idx : ℕ := H.index
  have hidx_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr H.index_pos
  have hMpi_pos : (0 : ℝ) < (M : ℝ) / Real.pi := div_pos (Nat.cast_pos.mpr hM) Real.pi_pos
  have hN4pi_pos : (0 : ℝ) < (N : ℝ) / (4 * Real.pi) :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos N)) (by positivity)
  let S : ℝ := ∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
    (∑' g : ℕ, ‖LSeries.term (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * (σ : ℂ)) g‖) *
    (∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦
      ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff m‖ ^ 2 : ℝ) : ℂ))
      (((σ + (k : ℝ) - 1 : ℝ) : ℂ)) n‖)
  have _hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  let C₀ : ℝ := (idx : ℝ)⁻¹ * (2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
    ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) * S)
  refine ⟨C₀ + 1, by dsimp only [C₀]; positivity, fun t ↦ ?_⟩
  let w : ℂ := (σ : ℂ) - (t : ℂ) * Complex.I
  have hw_re : w.re = σ := by simp [w]
  have hwk_eq : w + (k : ℂ) - 1 = (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I) := by
    simp only [w]; push_cast; ring
  have hid := thetaWeakFEPair_Lambda_eq_complex_unfold hk f hfχ hM hMN (w := w)
    (by rw [hw_re]; exact hσ)
  have hnorm_sum : ‖∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
      LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * w) *
      LSeries (fun n : ℕ ↦
        ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
        (w + (k : ℂ) - 1)‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * w)‖ ≤
        ∑' g : ℕ, ‖LSeries.term (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * (σ : ℂ)) g‖ := by
      have hs1 : LSeriesSummable (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * w) :=
        LSeriesSummable_rayFilterCoeff M _ (by
          simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, hw_re]; linarith)
      refine (norm_tsum_le_tsum_norm hs1.norm).trans_eq (tsum_congr fun g ↦ ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, hw_re, ofReal_re]
    have h2 : ‖LSeries (fun n : ℕ ↦
          ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
          (w + (k : ℂ) - 1)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦
          ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff m‖ ^ 2 : ℝ) : ℂ))
          (((σ + (k : ℝ) - 1 : ℝ) : ℂ)) n‖ := by
      have hs2 := LSeriesSummable_norm_sq_gamma_cusp (gammaSlashCusp f (cuspRepSL2 r))
        (w := w + (k : ℂ) - 1) (by simp only [sub_re, add_re, hw_re, natCast_re, one_re]; linarith)
      refine (norm_tsum_le_tsum_norm hs2.norm).trans_eq (tsum_congr fun n ↦ ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp [hw_re]
    exact mul_le_mul h1 h2 (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hnorm_id := congrArg norm hid
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_ofNat] at hnorm_id
  have hMpi_n : ‖((M : ℂ) / (Real.pi : ℂ)) ^ w‖ = ((M : ℝ) / Real.pi) ^ σ := by
    rw [show ((M : ℂ) / (Real.pi : ℂ)) = (((M : ℝ) / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hMpi_pos, hw_re]
  have hN4pi_n : ‖((N : ℂ) / (4 * Real.pi : ℂ)) ^ (w + (k : ℂ) - 1)‖ =
      ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) := by
    rw [show ((N : ℂ) / (4 * Real.pi : ℂ)) = (((N : ℝ) / (4 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hN4pi_pos]
    simp [hw_re]
  rw [hMpi_n, hN4pi_n, hwk_eq] at hnorm_id
  rw [hwk_eq] at hnorm_sum
  have hle : (idx : ℝ) * ‖(thetaWeakFEPair f M hM).Λ w‖ ≤
      (2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
          ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) * S) *
        ‖Complex.Gamma w‖ *
        ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := by
    rw [show (idx : ℝ) * ‖(thetaWeakFEPair f M hM).Λ w‖ =
      2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ * ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
        ‖Complex.Gamma w‖ *
        ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ *
        ‖∑ r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N,
          LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * w) *
          LSeries (fun n : ℕ ↦
            ((‖(qExpansion (N : ℝ) (gammaSlashCusp f (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
            (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ from hnorm_id]
    have hnn : 0 ≤ 2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
        ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) *
        ‖Complex.Gamma w‖ * ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ :=
      by positivity
    exact (mul_le_mul_of_nonneg_left hnorm_sum hnn).trans_eq (by ring)
  have hdiv : ‖(thetaWeakFEPair f M hM).Λ w‖ ≤
      C₀ * ‖Complex.Gamma w‖ *
        ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := by
    calc ‖(thetaWeakFEPair f M hM).Λ w‖
        = (idx : ℝ)⁻¹ * ((idx : ℝ) * ‖(thetaWeakFEPair f M hM).Λ w‖) := by
          field_simp [hidx_pos.ne']
      _ ≤ (idx : ℝ)⁻¹ *
            ((2 * (N : ℝ) * ((M : ℝ) / Real.pi) ^ σ *
              ((N : ℝ) / (4 * Real.pi)) ^ (σ + (k : ℝ) - 1) * S) *
              ‖Complex.Gamma w‖ *
              ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hidx_pos.le)
      _ = C₀ * ‖Complex.Gamma w‖ *
            ‖Complex.Gamma (((σ + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := by
          dsimp only [C₀]; ring
  exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) (norm_nonneg _)) (norm_nonneg _))

end AnalyticRankExpDecay.ThetaRankinSelberg

end

end
