module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Multiplicative

import AnalyticRankExpDecay.Shimura.ZeroOrder.CuspUnfold
import AnalyticRankExpDecay.Shimura.ZeroOrder.RankOne.Lattice

/-!
# Rank one of the cusp Rankin–Selberg data implies multiplicativity of the theta pieces

`CuspRSRankOne g` says that `c₀ ↦ 𝓛(c₀; s)` is log-modular on the divisors of `q` for
`Re s > k`. Then the theta pieces are multiplicative (`thetaMultiplicative_of_cuspRSRankOne`):

* For real `x > k`, `𝓛(q; x) ≠ 0`: every summand is a nonnegative real number, and the class
  `c₀ = q` contains the cusp `∞`, whose series has a positive term since `g ≠ 0`.
* By `thetaL_eq_cuspRS`, `idx · Λ_M = K(s) (M/π)^s ∑_{c₀ ∣ q} (M/(M, c₀))^{-2s} 𝓛(c₀)`, a weighted
  divisor sum of a log-modular function that does not vanish at `q`, hence log-modular in `M`
  (`RankOne.logModular_weightedSum`). With `(M/π)^s (M'/π)^s = ((M, M')/π)^s ([M, M']/π)^s` this is
  multiplicativity for real `s > 1`.
* Each `Λ_M` is analytic on the connected set `ℂ \ {0, 1}`, and the identity theorem extends the
  identity from the real half-line `s > 1` to all `s ≠ 0, 1`.

## Main results

* `thetaMultiplicative_of_cuspRSRankOne`: `CuspRSRankOne g → ThetaMultiplicative g`.
-/

@[expose] public noncomputable section

open Complex Filter Topology AnalyticRankExpDecay AnalyticRankExpDecay.Shimura.RankinSelberg
open AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.ZeroOrder.RankOne
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder

/-! ### The cusp `∞` lies in the class `c₀ = q` -/

/-- The representative of the trivial cusp class has `(σ⁻¹)₁₀ ≡ 0 mod N`. -/
private theorem dvd_cuspRepSL2_one (N : ℕ) :
    (N : ℤ) ∣ (cuspRepSL2 (QuotientGroup.mk 1 : finiteQuotGammaN N ⧸ finiteHInftyGammaN N))⁻¹
      1 0 := by
  set r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N := QuotientGroup.mk 1 with hr_def
  set σ := cuspRepSL2 r with hσ_def
  have hr : r.out ∈ finiteHInftyGammaN N := by
    have h1 : (QuotientGroup.mk r.out : finiteQuotGammaN N ⧸ finiteHInftyGammaN N) =
        QuotientGroup.mk 1 := by rw [QuotientGroup.out_eq']
    have h2 := QuotientGroup.eq.mp h1
    simpa using (finiteHInftyGammaN N).inv_mem h2
  obtain ⟨x, hx, hxr⟩ := Subgroup.mem_map.mp hr
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hσ := cuspRepSL2_mk r
  have hker : (QuotientGroup.mk (ModularGroup.T ^ m) : PSL(2, ℤ))⁻¹ *
      (QuotientGroup.mk σ : PSL(2, ℤ)) ∈ gammaNProj N := by
    have h3 : finiteQuotGammaNHom N (QuotientGroup.mk (ModularGroup.T ^ m)) =
        finiteQuotGammaNHom N (QuotientGroup.mk σ) := by
      rw [hσ, ← hxr, QuotientGroup.mk_zpow]
    exact QuotientGroup.eq.mp h3
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hker
  obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp hker
  rw [QuotientGroup.mk'_apply] at hγeq
  have hc : γ⁻¹ * ((ModularGroup.T ^ m)⁻¹ * σ) ∈ Subgroup.center SL(2, ℤ) :=
    QuotientGroup.eq.mp hγeq
  obtain ⟨z, -, hzA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  set A := γ⁻¹ * ((ModularGroup.T ^ m)⁻¹ * σ) with hA_def
  have hσeq : σ = ModularGroup.T ^ m * (γ * A) := by
    rw [hA_def]; group
  have hA00 : A 0 0 = z := by
    rw [← hzA, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have hA10 : A 1 0 = 0 := by
    rw [← hzA, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)]
  have h10 : σ 1 0 = γ 1 0 * z := by
    rw [hσeq]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hA00, hA10]
  obtain ⟨-, -, hγ10, -⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
  have hdvd : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ10
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    ]
  change (N : ℤ) ∣ -σ 1 0
  rw [h10, dvd_neg]
  exact dvd_mul_of_dvd_left hdvd z

/-! ### Positivity of `𝓛(q; x)` for real `x > k` -/

private theorem rsForm_coe_ne_zero (g : HolomorphicNewform) :
    (⇑(rsForm g) : UpperHalfPlane → ℂ) ≠ 0 := by
  intro h0
  have h1 := g.normalized
  have h2 : (⇑g.f : UpperHalfPlane → ℂ) = 0 := h0
  rw [h2, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

private theorem gammaSlashCusp_coe_ne_zero (g : HolomorphicNewform) (σ : SL(2, ℤ)) :
    (⇑(gammaSlashCusp (rsForm g) σ) : UpperHalfPlane → ℂ) ≠ 0 := by
  intro h0
  apply rsForm_coe_ne_zero g
  have hcoe : (⇑(gammaSlashCusp (rsForm g) σ) : UpperHalfPlane → ℂ) =
      (⇑(rsForm g) ∣[(g.k : ℤ)] σ) := funext (coe_gammaSlashCusp _ _)
  rw [hcoe] at h0
  have h1 : (⇑(rsForm g) ∣[(g.k : ℤ)] σ) ∣[(g.k : ℤ)] σ⁻¹ = ⇑(rsForm g) := by
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  rw [← h1, h0, SlashAction.zero_slash]

private theorem exists_qExpansion_coeff_ne_zero (g : HolomorphicNewform) (σ : SL(2, ℤ)) :
    ∃ n : ℕ, n ≠ 0 ∧
      (UpperHalfPlane.qExpansion (g.q : ℝ) (gammaSlashCusp (rsForm g) σ)).coeff n ≠ 0 := by
  have hh : (0 : ℝ) < g.q := Nat.cast_pos.mpr (by have := g.one_le_q; omega)
  have hΓ : (g.q : ℝ) ∈ ((CongruenceSubgroup.Gamma g.q : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have : Fact (IsCusp OnePoint.infty ((CongruenceSubgroup.Gamma g.q : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ))) := ⟨Subgroup.isCusp_of_mem_strictPeriods hh hΓ⟩
  by_contra hcon
  push Not at hcon
  have hz : UpperHalfPlane.qExpansion (g.q : ℝ) (gammaSlashCusp (rsForm g) σ) = 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using CuspFormClass.qExpansion_coeff_zero (gammaSlashCusp (rsForm g) σ) hh hΓ
    · simpa using hcon n hn
  exact gammaSlashCusp_coe_ne_zero g σ ((UpperHalfPlane.qExpansion_eq_zero_iff hh
    (SlashInvariantFormClass.periodic_comp_ofComplex _ hΓ) (ModularFormClass.holo _)
    (ModularFormClass.bdd_at_infty _)).mp hz)

/-- An `LSeries` of squared norms at a real point is a nonnegative real number, positive when some
coefficient of positive index is nonzero. -/
private theorem LSeries_normSq_eq_ofReal {b : ℕ → ℂ} {x : ℝ}
    (hs : LSeriesSummable (fun n : ℕ => ((‖b n‖ ^ 2 : ℝ) : ℂ)) x) :
    ∃ t : ℝ, 0 ≤ t ∧ ((∃ n, n ≠ 0 ∧ b n ≠ 0) → 0 < t) ∧
      LSeries (fun n : ℕ => ((‖b n‖ ^ 2 : ℝ) : ℂ)) x = t := by
  set B : ℕ → ℝ := fun n => if n = 0 then 0 else ‖b n‖ ^ 2 / (n : ℝ) ^ x with hB
  have hterm : ∀ n, LSeries.term (fun n : ℕ => ((‖b n‖ ^ 2 : ℝ) : ℂ)) x n = (B n : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [B]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [B, ite_eq_right hn, Complex.ofReal_div]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hB_nn : ∀ n, 0 ≤ B n := by
    intro n; simp only [B]; split_ifs <;> positivity
  have hsum : Summable B := by
    have : Summable fun n => (B n : ℂ) := by
      have h' := hs
      unfold LSeriesSummable at h'
      rwa [show LSeries.term (fun n : ℕ => ((‖b n‖ ^ 2 : ℝ) : ℂ)) x = fun n => (B n : ℂ) from
        funext hterm] at h'
    exact Complex.summable_ofReal.mp this
  refine ⟨∑' n, B n, tsum_nonneg hB_nn, ?_, ?_⟩
  · rintro ⟨n, hn, hbn⟩
    refine hsum.tsum_pos hB_nn n ?_
    simp only [B, ite_eq_right hn]
    have : 0 < ‖b n‖ := norm_pos_iff.mpr hbn
    have : (0 : ℝ) < (n : ℝ) ^ x :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) x
    positivity
  · rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm

/-- `𝓛(q; x) ≠ 0` for real `x > k`: the class `c₀ = q` contains the cusp `∞`. -/
private theorem cuspRS_level_ne_zero (g : HolomorphicNewform) {x : ℝ} (hx : (g.k : ℝ) < x) :
    cuspRS g g.q (x : ℂ) ≠ 0 := by
  classical
  let : Fintype (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :=
    @Fintype.ofFinite _ (@Finite.of_surjective _ _ (finite_finiteQuotGammaN g.q) _
      (QuotientGroup.mk_surjective))
  have key : ∀ r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q, ∃ t : ℝ, 0 ≤ t ∧
      ((∃ n, n ≠ 0 ∧ (UpperHalfPlane.qExpansion (g.q : ℝ)
        (gammaSlashCusp (rsForm g) (cuspRepSL2 r))).coeff n ≠ 0) → 0 < t) ∧
      LSeries (fun n : ℕ => ((‖(UpperHalfPlane.qExpansion (g.q : ℝ)
        (gammaSlashCusp (rsForm g) (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ)) x = t :=
    fun r => LSeries_normSq_eq_ofReal
      (LSeriesSummable_norm_sq_gamma_cusp (gammaSlashCusp (rsForm g) (cuspRepSL2 r))
        (by simpa using hx))
  choose t ht0 htpos hteq using key
  set r₀ : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q := QuotientGroup.mk 1
  have hr₀ : Nat.gcd ((cuspRepSL2 r₀)⁻¹ 1 0).natAbs g.q = g.q :=
    Nat.gcd_eq_right (Int.natCast_dvd.mp (dvd_cuspRepSL2_one g.q))
  unfold cuspRS
  simp_rw [hteq]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  refine (lt_of_lt_of_le (htpos r₀ (exists_qExpansion_coeff_ne_zero g _)) ?_).ne'
  exact Finset.single_le_sum (f := t) (fun r _ => ht0 r)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩)

/-! ### Multiplicativity on the real half-line `x > 1` -/

private theorem unfoldIdx_ne_zero (g : HolomorphicNewform) : (unfoldIdx g : ℂ) ≠ 0 := by
  let H : Subgroup (CongruenceSubgroup.Gamma0 g.q).withCenter :=
    (CongruenceSubgroup.Gamma g.q).withCenter.subgroupOf (CongruenceSubgroup.Gamma0 g.q).withCenter
  have _ : H.FiniteIndex := inferInstance
  exact Nat.cast_ne_zero.mpr H.index_pos.ne'

private theorem thetaL_mul_real (g : HolomorphicNewform) (h : CuspRSRankOne g) {M M' : ℕ}
    (hM : M ∣ level g) (hM' : M' ∣ level g) {x : ℝ} (hx : 1 < x) :
    thetaL g M x * thetaL g M' x =
      thetaL g (Nat.gcd M M') x * thetaL g (Nat.lcm M M') x := by
  have hq0 : g.q ≠ 0 := by have := g.one_le_q; omega
  have hposN : ∀ {N : ℕ}, N ∣ g.q → 0 < N := fun {N} hN =>
    Nat.pos_of_ne_zero fun h0 => hq0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hN))
  have hM : M ∣ g.q := hM
  have hM' : M' ∣ g.q := hM'
  have hG : Nat.gcd M M' ∣ g.q := (Nat.gcd_dvd_left M M').trans hM
  have hL : Nat.lcm M M' ∣ g.q := Nat.lcm_dvd hM hM'
  set s : ℂ := (x : ℂ) with hs_def
  have hs : 1 < s.re := by simpa [s] using hx
  have hk : (2 : ℝ) ≤ g.k := by exact_mod_cast g.two_le_k
  set w : ℂ := s + (g.k : ℂ) - 1 with hw_def
  have hw : w = ((x + g.k - 1 : ℝ) : ℂ) := by simp [w, s]
  set φ : ℕ → ℂ := fun n => (n : ℂ) ^ (-(2 * s)) with hφ_def
  have hφ : ∀ a b : ℕ, φ (a * b) = φ a * φ b := by
    intro a b
    simp only [φ, Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow a b _
  set f : ℕ → ℂ := fun c => cuspRS g c w with hf_def
  have hf : LogModular g.q f := fun a b ha hb =>
    h a b ha hb w (by rw [hw, Complex.ofReal_re]; linarith)
  have hfq : f g.q ≠ 0 := by
    simp only [f]
    rw [hw]
    exact cuspRS_level_ne_zero g (by linarith)
  have hS := logModular_weightedSum φ hφ g.q hq0 f hf hfq M M' hM hM'
  set K : ℂ := 2 * (g.q : ℂ) * ((g.q : ℂ) / (4 * Real.pi : ℂ)) ^ w * Complex.Gamma s *
    Complex.Gamma w * riemannZeta (2 * s) with hK
  have hunf : ∀ {N : ℕ}, N ∣ g.q → (unfoldIdx g : ℂ) * thetaL g N s =
      K * ((N : ℂ) / (Real.pi : ℂ)) ^ s * weightedSum φ g.q f N := by
    intro N hN
    rw [thetaL_eq_cuspRS g (hposN hN) hN hs]
    simp only [K, weightedSum, φ, f, w]
    ring
  have hpow : ((M : ℂ) / (Real.pi : ℂ)) ^ s * ((M' : ℂ) / (Real.pi : ℂ)) ^ s =
      (((Nat.gcd M M' : ℕ) : ℂ) / (Real.pi : ℂ)) ^ s *
        (((Nat.lcm M M' : ℕ) : ℂ) / (Real.pi : ℂ)) ^ s := by
    have hcast : ∀ N : ℕ, ((N : ℂ) / (Real.pi : ℂ)) = (((N : ℝ) / Real.pi : ℝ) : ℂ) := by
      intro N; push_cast; rfl
    simp only [hcast]
    rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    congr 1
    have hgl : ((Nat.gcd M M' : ℕ) : ℝ) * ((Nat.lcm M M' : ℕ) : ℝ) = (M : ℝ) * (M' : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm M M'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    linarith [hgl]
  have hidx := unfoldIdx_ne_zero g
  have key : (unfoldIdx g : ℂ) ^ 2 * (thetaL g M s * thetaL g M' s) =
      (unfoldIdx g : ℂ) ^ 2 * (thetaL g (Nat.gcd M M') s * thetaL g (Nat.lcm M M') s) := by
    calc (unfoldIdx g : ℂ) ^ 2 * (thetaL g M s * thetaL g M' s)
        = ((unfoldIdx g : ℂ) * thetaL g M s) * ((unfoldIdx g : ℂ) * thetaL g M' s) := by ring
      _ = K ^ 2 * (((M : ℂ) / (Real.pi : ℂ)) ^ s * ((M' : ℂ) / (Real.pi : ℂ)) ^ s) *
            (weightedSum φ g.q f M * weightedSum φ g.q f M') := by
          rw [hunf hM, hunf hM']; ring
      _ = K ^ 2 * ((((Nat.gcd M M' : ℕ) : ℂ) / (Real.pi : ℂ)) ^ s *
            (((Nat.lcm M M' : ℕ) : ℂ) / (Real.pi : ℂ)) ^ s) *
            (weightedSum φ g.q f (Nat.gcd M M') * weightedSum φ g.q f (Nat.lcm M M')) := by
          rw [hpow, hS]
      _ = ((unfoldIdx g : ℂ) * thetaL g (Nat.gcd M M') s) *
            ((unfoldIdx g : ℂ) * thetaL g (Nat.lcm M M') s) := by
          rw [hunf hG, hunf hL]; ring
      _ = _ := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hidx) key

/-! ### Analytic continuation to `s ≠ 0, 1` -/

/-- `Λ_N` is differentiable off its poles `0, 1`. -/
private theorem differentiableAt_thetaL (g : HolomorphicNewform) {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) : DifferentiableAt ℂ (thetaL g N) z := by
  have hfun : thetaL g N = (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) N hN).Λ :=
    funext fun z => by simp [thetaL, hN]
  rw [hfun]
  refine WeakFEPair.differentiableAt_Λ _ (Or.inl hz0) (Or.inl ?_)
  rw [ThetaRankinSelberg.thetaWeakFEPair_k]
  simpa using hz1

/-- **Rank one of the cusp Rankin–Selberg data gives multiplicative theta pieces.** -/
theorem thetaMultiplicative_of_cuspRSRankOne (g : HolomorphicNewform) (h : CuspRSRankOne g) :
    ThetaMultiplicative g := by
  intro M M' hM hM' s hs0 hs1
  have hq0 : g.q ≠ 0 := by have := g.one_le_q; omega
  have hposN : ∀ {N : ℕ}, N ∣ level g → 0 < N := fun {N} hN =>
    Nat.pos_of_ne_zero fun h0 => hq0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hN))
  have hG : Nat.gcd M M' ∣ level g := (Nat.gcd_dvd_left M M').trans hM
  have hL : Nat.lcm M M' ∣ level g := Nat.lcm_dvd hM hM'
  set U : Set ℂ := ({0, 1} : Set ℂ)ᶜ with hU
  have hUopen : IsOpen U := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have hUconn : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.toFinite ({0, 1} : Set ℂ)).countable).isPreconnected
  have hdiff : ∀ {N : ℕ}, N ∣ level g → DifferentiableOn ℂ (thetaL g N) U := by
    intro N hN z hz
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact (differentiableAt_thetaL g (hposN hN) hz.1 hz.2).differentiableWithinAt
  set F : ℂ → ℂ := fun z => thetaL g M z * thetaL g M' z -
    thetaL g (Nat.gcd M M') z * thetaL g (Nat.lcm M M') z with hF
  have hFan : AnalyticOnNhd ℂ F U :=
    (((hdiff hM).mul (hdiff hM')).sub ((hdiff hG).mul (hdiff hL))).analyticOnNhd hUopen
  have h2U : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), F z = 0 := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' (2 : ℝ) (2 : ℂ) (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact_mod_cast (ne_of_gt (Set.mem_Ioi.mp hx))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_eq_zero.mpr (thetaL_mul_real g h hM hM' (by linarith [Set.mem_Ioi.mp hx]))
  have hsU : s ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hs0, hs1⟩
  exact sub_eq_zero.mp (hFan.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn h2U hfreq hsU)

end AnalyticRankExpDecay.Shimura.ZeroOrder
