module

public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.NewForms.Gamma1
import AnalyticRankExpDecay.Shimura.Eisenstein.Basic
import AnalyticRankExpDecay.Shimura.Theta
import AnalyticRankExpDecay.Shimura.Unfolding.Coset
import AnalyticRankExpDecay.Shimura.Unfolding.StripIntegral

/-!
# Unfolding Shimura's integral

For a newform `g` of level `q` and weight `k`, `N = 4q`, `Re s > 2` and `w = 2s + k - 1`,

`∫_{Γ₀(N)\ℍ} g(z) conj(θ(z)) E(z, s) y^k dμ = 2 Γ(s+k-1) (4π)^{-(s+k-1)} ∑_{m ≥ 1} λ(m²) m^{-w}`.

The integrand is `Γ₀(N)`-invariant (the transformation laws of `θ` and `E`, `k` even), so the
coset sum `gamma0Integral` is the integral over a fundamental domain of `±Γ₀(N)`. The bottom rows
of the Eisenstein series are the cosets `Γ_∞ \ Γ₀(N)` (`Unfolding/Coset.lean`), which unfolds the
integral to the vertical strip `{0 < Re z ≤ 1}`, a fundamental domain of `Γ_∞`
(`Unfolding/Strip.lean`); Tonelli is justified by the absolute convergence of the Eisenstein
series. The strip integral is computed in `Unfolding/StripIntegral.lean`.

## Main results

* `AnalyticRankExpDecay.Shimura.unfolding`: the identity above.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 13.
-/

@[expose] public section

open Complex UpperHalfPlane MeasureTheory CongruenceSubgroup Function

open scoped MatrixGroups Pointwise ComplexConjugate

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open Unfolding

/-- **The unfolding identity, pointwise**: for `γ ∈ Γ₀(4q)` with bottom row `(c, d)`,
`g(z) conj(θ(z)) conj(j(γ, z))^{-(2k-1)} Im(γz)^s y^k = ψ(γz)`. -/
private theorem term_eq_psi (g : HolomorphicNewform) (s : ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 (4 * level g)) (z : ℍ) :
    g.f z * conj (thetaS z) * eisTerm (2 * (weight g : ℤ) - 1) s z (γ 1 0, γ 1 1) *
        ((z.im ^ g.k : ℝ) : ℂ) = unfoldedIntegrand g s (γ • z) := by
  have hc : ((4 * level g : ℕ) : ℤ) ∣ γ 1 0 := mem_Gamma0_iff_dvd.mp hγ
  have hγq : γ ∈ Gamma0 g.q := mem_Gamma0_iff_dvd.mpr
    ((Int.natCast_dvd_natCast.mpr (dvd_mul_left g.q 4)).trans hc)
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr
    ((Int.natCast_dvd_natCast.mpr (dvd_mul_right 4 (level g))).trans hc)
  set u : ℂ := ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) with hu
  have hden : UpperHalfPlane.denom γ z = u := by rw [ModularGroup.denom_apply]
  have hu0 : u ≠ 0 := hden ▸ UpperHalfPlane.denom_ne_zero γ z
  have hJ : shimuraJ γ z ^ (2 * g.k) = u ^ g.k := shimuraJ_pow_of_even hγ4 z g.even_k
  set J := shimuraJ γ z with hJdef
  have hJ0 : J ≠ 0 := by
    intro h; rw [h, zero_pow (by have := g.two_le_k; omega)] at hJ
    exact pow_ne_zero _ hu0 hJ.symm
  have hJc : conj J ^ (2 * g.k) = conj u ^ g.k := by rw [← map_pow, hJ, map_pow]
  have hJc0 : conj J ≠ 0 := (map_ne_zero _).mpr hJ0
  have hzpow : conj J ^ (-(2 * (weight g : ℤ) - 1)) = conj J / conj u ^ g.k := by
    rw [show -(2 * (weight g : ℤ) - 1) = 1 + (-((2 * g.k : ℕ) : ℤ)) by
      simp only [weight]; push_cast; ring, zpow_add₀ hJc0, zpow_one, zpow_neg, zpow_natCast, hJc,
      div_eq_mul_inv]
  have him : (γ • z).im = z.im / Complex.normSq u := by
    rw [ModularGroup.im_smul_eq_div_normSq, hden]
  have himRow : imRow (γ 1 0, γ 1 1) z = (γ • z).im := by rw [him, imRow]
  have hnorm : ((Complex.normSq u : ℝ) : ℂ) = u * conj u := (Complex.mul_conj u).symm
  have hgf : g.f (γ • z) = u ^ g.k * g.f z := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' g.f hγq, hden, zpow_natCast]
  have hθ : thetaS (γ • z) = J * thetaS z := thetaS_smul hγ4 z
  have hk' : (((γ • z).im ^ g.k : ℝ) : ℂ) = ((z.im : ℝ) : ℂ) ^ g.k / (u * conj u) ^ g.k := by
    rw [him, Complex.ofReal_pow, Complex.ofReal_div, hnorm, div_pow]
  unfold eisTerm unfoldedIntegrand
  rw [himRow, hgf, hθ, show pairJ (γ 1 0, γ 1 1).1 (γ 1 0, γ 1 1).2 z = J from rfl, hzpow, hk',
    map_mul]
  have hcu0 : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  field_simp
  push_cast
  ring_nf

theorem unfolding (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) :
    gamma0Integral (4 * level g)
        (shimuraIntegrand g (shimuraEis (4 * level g) (2 * (weight g : ℤ) - 1) s)) =
      2 * Complex.Gamma (s + weight g - 1) * (4 * Real.pi : ℂ) ^ (-(s + weight g - 1)) *
        LSeries (fun m => heckeEigenC g (m ^ 2)) (weightShift (weight g) s) := by
  set N := 4 * level g with hNdef
  set n : ℤ := 2 * (weight g : ℤ) - 1 with hndef
  have hq := g.one_le_q
  have hN2 : 2 ≤ N := by simp only [N, level]; omega
  have hN4 : 4 ∣ N := dvd_mul_right 4 _
  have hn1 : 1 ≤ n := by have := g.two_le_k; simp only [n, weight]; omega
  have : NeZero N := ⟨by omega⟩
  set Φ := shimuraIntegrand g (shimuraEis N n s) with hΦ
  set F : ℍ → ℂ := unfoldedIntegrand g s with hFdef
  -- the integrand as a series over `Γ_∞ \ Γ₀(N)`
  have hterm : ∀ (p : eisPairs N) (z : ℍ), g.f z * conj (thetaS z) * eisTerm n s z p *
      ((z.im ^ g.k : ℝ) : ℂ) = F (liftRow p • z) := by
    intro p z
    have := term_eq_psi g s (liftRow_mem p) z
    simp only [liftRow_one_zero, liftRow_one_one, Prod.mk.eta] at this
    exact this
  have hΦ_eq : ∀ z, Φ z = ∑' p : eisPairs N, F (liftRow p • z) := by
    intro z
    simp only [Φ, shimuraIntegrand, shimuraEis]
    rw [← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun p => hterm p z
  let Hinf := pslGammaInfty.subgroupOf (pslGamma0 N)
  let e : eisPairs N ≃ pslGamma0 N ⧸ Hinf :=
    Equiv.ofBijective (rowCoset N) (rowCoset_bijective hN2)
  have hF_inv : ∀ (h : pslGammaInfty) (τ : ℍ), F ((h : PSL(2, ℤ)) • τ) = F τ :=
    pslGammaInfty_smul (unfoldedIntegrand_vadd g s)
  have hΦ_q : ∀ z, Φ z = ∑' q : pslGamma0 N ⧸ Hinf, F ((q.out : PSL(2, ℤ))⁻¹ • z) := by
    intro z
    rw [hΦ_eq, ← e.tsum_eq]
    exact tsum_congr fun p => apply_liftRow_smul_eq_coset (unfoldedIntegrand_vadd g s) p z
  have hΦ_cont : Continuous Φ := by
    simp only [Φ]
    exact (((continuous_newform g).mul (Complex.continuous_conj.comp continuous_thetaS)).mul
      (continuous_shimuraEis hn1 hs)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  -- the fundamental domains
  let D0 : Set ℍ := ⋃ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((p.out)⁻¹ • ModularGroup.fdo)
  have hD0 : IsFundamentalDomain (pslGamma0 N) D0 volume :=
    ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
  let Dtilde : Set ℍ := ⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : PSL(2, ℤ))⁻¹ • D0)
  have hDtilde_sub : IsFundamentalDomain Hinf
      (⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : pslGamma0 N)⁻¹ • D0)) volume :=
    hD0.subgroup_iUnion_out_inv_smul Hinf
  have hDtilde_eq : (⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : pslGamma0 N)⁻¹ • D0)) = Dtilde := by
    refine Set.iUnion_congr fun q ↦ ?_
    rfl
  have hDtilde : IsFundamentalDomain pslGammaInfty Dtilde volume := by
    have h1 := (hDtilde_eq ▸ hDtilde_sub).of_subgroupOf
    rwa [inf_of_le_left (pslGammaInfty_le_pslGamma0 N)] at h1
  have hS : IsFundamentalDomain pslGammaInfty strip volume :=
    isFundamentalDomain_verticalStrip_Ioc
  have hF_int_S : IntegrableOn F strip volume := integrableOn_unfoldedIntegrand g hs
  have hF_int_Dtilde : IntegrableOn F Dtilde volume :=
    (hDtilde.integrableOn_iff hS hF_inv).mpr hF_int_S
  have hD0_null : ∀ q : pslGamma0 N ⧸ Hinf,
      NullMeasurableSet ((q.out : PSL(2, ℤ))⁻¹ • D0) volume := fun q ↦
    hD0.nullMeasurableSet_smul q.out⁻¹
  have hD0_disj : Pairwise (AEDisjoint volume on
      fun q : pslGamma0 N ⧸ Hinf ↦ (q.out : PSL(2, ℤ))⁻¹ • D0) := by
    intro q₁ q₂ hne
    refine hD0.aedisjoint (i := q₁.out⁻¹) (j := q₂.out⁻¹) fun heq ↦ hne ?_
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, inv_inj.mp heq]
  have hsum_F_norm : Summable fun q : pslGamma0 N ⧸ Hinf ↦
      ∫ w in (q.out : PSL(2, ℤ))⁻¹ • D0, ‖F w‖ ∂volume :=
    (MeasureTheory.hasSum_integral_iUnion_ae hD0_null hD0_disj hF_int_Dtilde.norm).summable
  have hsum_F_D0 : Summable fun q : pslGamma0 N ⧸ Hinf ↦
      ∫ z in D0, ‖F ((q.out : PSL(2, ℤ))⁻¹ • z)‖ ∂volume := by
    refine hsum_F_norm.congr fun q ↦ ?_
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹ volume).setIntegral_image_emb
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) (fun w ↦ ‖F w‖) D0
    simpa [Set.image_smul] using hmp
  have hF_int_piece : ∀ q : pslGamma0 N ⧸ Hinf,
      IntegrableOn (fun z ↦ F ((q.out : PSL(2, ℤ))⁻¹ • z)) D0 volume := fun q ↦ by
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹
      (volume : Measure ℍ)).integrableOn_image
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) (f := F) (s := D0)
    have hq_sub : ((q.out : PSL(2, ℤ))⁻¹ • D0) ⊆ Dtilde :=
      Set.subset_iUnion (fun q : pslGamma0 N ⧸ Hinf ↦ ((q.out : PSL(2, ℤ))⁻¹ • D0)) q
    exact hmp.mp (by simpa [Set.image_smul] using hF_int_Dtilde.mono_set hq_sub)
  have hsum_F_eq :
      (∫ z in D0, (∑' q : pslGamma0 N ⧸ Hinf, F ((q.out : PSL(2, ℤ))⁻¹ • z)) ∂volume) =
      ∑' q : pslGamma0 N ⧸ Hinf, ∫ z in D0, F ((q.out : PSL(2, ℤ))⁻¹ • z) ∂volume :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int_piece hsum_F_D0).symm
  have hhasSum_F := MeasureTheory.hasSum_integral_iUnion_ae hD0_null hD0_disj hF_int_Dtilde
  have htsum_Dtilde : (∑' q : pslGamma0 N ⧸ Hinf,
        ∫ z in D0, F ((q.out : PSL(2, ℤ))⁻¹ • z) ∂volume) =
      ∫ w in Dtilde, F w ∂volume := by
    rw [← hhasSum_F.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹ volume).setIntegral_image_emb
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) F D0
    simpa [Set.image_smul] using hmp.symm
  have hDtilde_S : (∫ w in Dtilde, F w ∂volume) = ∫ w in strip, F w ∂volume :=
    hDtilde.setIntegral_eq hS hF_inv
  have hΦfun : Φ = fun z => ∑' q : pslGamma0 N ⧸ Hinf, F ((q.out : PSL(2, ℤ))⁻¹ • z) :=
    funext hΦ_q
  have hΦ_int_D0 : IntegrableOn Φ D0 volume := by
    have h := integrable_tsum_of_summable_integral_norm (μ := volume.restrict D0)
      hF_int_piece hsum_F_D0 (by rw [← hΦfun]; exact hΦ_cont.aestronglyMeasurable)
    rw [← hΦfun] at h
    exact h
  have hunfold : ∫ z in D0, Φ z = ∫ z in strip, F z := by
    rw [hΦfun, hsum_F_eq, htsum_Dtilde, hDtilde_S]
  -- from the coset sum to the integral over `D0`
  have : (Gamma0 N).withCenter.FiniteIndex := Subgroup.finiteIndex_of_le (Gamma0 N).le_withCenter
  let : Fintype (SL(2, ℤ) ⧸ (Gamma0 N).withCenter) := Fintype.ofFinite _
  have hcos : gamma0Integral N Φ =
      ∑ᶠ r : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ∫ τ in ModularGroup.fd, Φ ((r.out)⁻¹ • τ) :=
    finsum_quotient_out_congr (withCenter_Gamma0 N).symm
      (fun σ => ∫ τ in ModularGroup.fd, Φ (σ⁻¹ • τ))
  have hpiece : ∀ r : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
      ∫ τ in ModularGroup.fd, Φ ((r.out)⁻¹ • τ) = ∫ w in (r.out)⁻¹ • ModularGroup.fdo, Φ w := by
    intro r
    have hmp := (measurePreserving_smul (r.out)⁻¹ (volume : Measure ℍ)).setIntegral_image_emb
      (measurableEmbedding_const_smul (r.out)⁻¹) Φ ModularGroup.fd
    rw [Set.image_smul] at hmp
    rw [← hmp]
    have hae : ((r.out)⁻¹ • ModularGroup.fd : Set ℍ) =ᵐ[volume]
        ((r.out)⁻¹ • ModularGroup.fdo) := by
      rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
      exact (MeasureTheory.smul_set_ae_eq _).mpr ModularGroup.fd_ae_eq_fdo
    exact setIntegral_congr_set hae
  rw [hcos, finsum_eq_sum_of_fintype]
  simp_rw [hpiece]
  rw [← integral_iUnion_fintype (fun r => (ModularGroup.isOpen_smul_fdo _).measurableSet)
    (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter (Gamma0 N))
    (fun r => hΦ_int_D0.mono_set (Set.subset_iUnion
      (fun p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter => (p.out)⁻¹ • ModularGroup.fdo) r))]
  change ∫ z in D0, Φ z = _
  rw [hunfold, hFdef, integral_unfoldedIntegrand g hs]
  rfl


end AnalyticRankExpDecay.Shimura

end

end
