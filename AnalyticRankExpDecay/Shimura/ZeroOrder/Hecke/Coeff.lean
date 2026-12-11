module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.CuspSeries

/-!
# Fourier coefficients of `g ∣ σ` at width `q`

For a newform `g` of level `q` and `σ ∈ SL₂(ℤ)`, `g ∣[k] σ` is invariant under `Γ(q)`, hence has
an expansion in `e(nτ/q)`; `slashCoeff g σ n` is its `n`-th coefficient. The coefficients depend on
`σ` only through its reduction `reductionHom g σ ∈ SL₂(ℤ/q)`, a right translation by `T^j`
multiplies them by the phase `e(nj/q)`, and the sign of `σ` drops out because the weight is even.

## Main definitions

* `reductionHom`: the reduction `SL₂(ℤ) → SL₂(ℤ/q)`.
* `slashCoeff`: the `n`-th coefficient of `g ∣[k] σ` at width `q`.

## Main results

* `hasSum_slashCoeff`, `slashCoeff_unique`: the expansion of `g ∣[k] σ` and the uniqueness of its
  coefficients.
* `slashCoeff_eq_of_reductionHom_eq`: `slashCoeff g σ` depends only on `σ mod q`.
* `slashCoeff_neg`: `slashCoeff g (-σ) = slashCoeff g σ`.
* `slashCoeff_mul_T_zpow`, `norm_slashCoeff_mul_T_zpow`: translation by `T^j` multiplies
  `slashCoeff g σ n` by `e(nj/q)`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.RankinSelberg
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- Reduction `SL₂(ℤ) → SL₂(ℤ/q)`. -/
def reductionHom (g : HolomorphicNewform) : SL(2, ℤ) →* SL(2, ZMod g.q) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod g.q))

/-- The `n`-th coefficient of `g ∣[k] σ` at width `q`. -/
def slashCoeff (g : HolomorphicNewform) (σ : SL(2, ℤ)) (n : ℕ) : ℂ :=
  (qExpansion (g.q : ℝ) (gammaSlashCusp (rsForm g) σ)).coeff n

/-- `q` is a strict period of `Γ(q)`. -/
theorem q_mem_strictPeriods (g : HolomorphicNewform) :
    (g.q : ℝ) ∈ ((CongruenceSubgroup.Gamma g.q).map (mapGL ℝ)).strictPeriods := by
  have h := ((CongruenceSubgroup.Gamma g.q).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
  rwa [CongruenceSubgroup.strictWidthInfty_Gamma] at h

theorem q_pos (g : HolomorphicNewform) : (0 : ℝ) < g.q := by
  exact_mod_cast NeZero.pos g.q

/-- The expansion `g ∣[k] σ (τ) = ∑_n slashCoeff g σ n · e(nτ/q)`. -/
theorem hasSum_slashCoeff (g : HolomorphicNewform) (σ : SL(2, ℤ)) (τ : ℍ) :
    HasSum (fun n => slashCoeff g σ n * Function.Periodic.qParam (g.q : ℝ) τ ^ n)
      ((⇑g.f ∣[(g.k : ℤ)] σ) τ) := by
  have h := ModularForm.hasSum_qExpansion (f := gammaSlashCusp (rsForm g) σ) (q_pos g)
    (q_mem_strictPeriods g) τ
  rw [coe_gammaSlashCusp] at h
  exact h

/-- The coefficients of an expansion of `g ∣[k] σ` at width `q` are `slashCoeff g σ`. -/
theorem slashCoeff_unique (g : HolomorphicNewform) (σ : SL(2, ℤ)) {c : ℕ → ℂ}
    (hc : ∀ τ : ℍ, HasSum (fun n => c n * Function.Periodic.qParam (g.q : ℝ) τ ^ n)
      ((⇑g.f ∣[(g.k : ℤ)] σ) τ))
    (n : ℕ) : c n = slashCoeff g σ n := by
  have := ModularFormClass.qExpansion_coeff_unique (f := gammaSlashCusp (rsForm g) σ)
    (c := c) (q_pos g) (q_mem_strictPeriods g) (fun τ => by
      rw [coe_gammaSlashCusp]; simpa [smul_eq_mul] using hc τ) n
  exact this

/-- `g ∣ γ = g` for `γ ∈ Γ₀(q)`. -/
theorem slash_Gamma0 (g : HolomorphicNewform) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 g.q) :
    ⇑g.f ∣[(g.k : ℤ)] γ = ⇑g.f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn g.f _ ⟨γ, hγ, rfl⟩

/-- `g ∣[k] σ` depends only on the reduction of `σ` modulo `q`. -/
theorem slash_eq_of_reductionHom_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : reductionHom g σ = reductionHom g σ') :
    ⇑g.f ∣[(g.k : ℤ)] σ = ⇑g.f ∣[(g.k : ℤ)] σ' := by
  have hγ : σ' * σ⁻¹ ∈ CongruenceSubgroup.Gamma g.q := by
    rw [CongruenceSubgroup.Gamma, MonoidHom.mem_ker]
    change reductionHom g (σ' * σ⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hγ0 : σ' * σ⁻¹ ∈ CongruenceSubgroup.Gamma0 g.q := Gamma_le_Gamma0 g.q hγ
  calc ⇑g.f ∣[(g.k : ℤ)] σ = (⇑g.f ∣[(g.k : ℤ)] (σ' * σ⁻¹)) ∣[(g.k : ℤ)] σ := by
        rw [slash_Gamma0 g hγ0]
    _ = ⇑g.f ∣[(g.k : ℤ)] σ' := by rw [← SlashAction.slash_mul, inv_mul_cancel_right]

/-- `slashCoeff g σ` depends only on the reduction of `σ` modulo `q`. -/
theorem slashCoeff_eq_of_reductionHom_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : reductionHom g σ = reductionHom g σ') :
    slashCoeff g σ = slashCoeff g σ' := by
  funext n
  apply slashCoeff_unique g σ'
  intro τ
  rw [← slash_eq_of_reductionHom_eq g h]
  exact hasSum_slashCoeff g σ τ

/-- The sign drops out: `slashCoeff g (-σ) = slashCoeff g σ` (the weight is even). -/
theorem slashCoeff_neg (g : HolomorphicNewform) (σ : SL(2, ℤ)) : slashCoeff g (-σ) = slashCoeff g
    σ := by
  funext n
  symm
  apply slashCoeff_unique g (-σ)
  intro τ
  have hneg : ⇑g.f ∣[(g.k : ℤ)] (-σ) = ⇑g.f ∣[(g.k : ℤ)] σ := by
    have h1 : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 g.q := by
      rw [CongruenceSubgroup.Gamma0_mem]; simp
    rw [show -σ = (-1 : SL(2, ℤ)) * σ by simp, SlashAction.slash_mul, slash_Gamma0 g h1]
  rw [hneg]
  exact hasSum_slashCoeff g σ τ

theorem qParam_add_int (g : HolomorphicNewform) (τ : ℍ) (j : ℤ) :
    Function.Periodic.qParam (g.q : ℝ) ((j : ℝ) +ᵥ τ) =
      cexp (2 * Real.pi * Complex.I * j / g.q) * Function.Periodic.qParam (g.q : ℝ) τ := by
  simp only [Function.Periodic.qParam, coe_vadd]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Right translation by `T^j` multiplies the coefficients by `e(nj/q)`. -/
theorem slashCoeff_mul_T_zpow (g : HolomorphicNewform) (σ : SL(2, ℤ)) (j : ℤ) (n : ℕ) :
    slashCoeff g (σ * ModularGroup.T ^ j) n = cexp (2 * Real.pi * Complex.I * j / g.q) ^ n *
        slashCoeff g σ n := by
  symm
  refine slashCoeff_unique g (σ * ModularGroup.T ^ j)
    (c := fun n => cexp (2 * Real.pi * Complex.I * j / g.q) ^ n * slashCoeff g σ n) (fun τ => ?_) n
  have hT : (⇑g.f ∣[(g.k : ℤ)] (σ * ModularGroup.T ^ j)) τ =
      (⇑g.f ∣[(g.k : ℤ)] σ) ((j : ℝ) +ᵥ τ) := by
    rw [SlashAction.slash_mul, ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul]
    have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ j))) (τ : ℂ) =
          1 := by
      rw [UpperHalfPlane.denom]
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
      simp
    rw [hd]; simp
  rw [hT]
  have h := hasSum_slashCoeff g σ ((j : ℝ) +ᵥ τ)
  rw [qParam_add_int] at h
  convert h using 2 with n
  ring

/-- Translation by `T^j` does not change `‖slashCoeff g σ n‖`. -/
theorem norm_slashCoeff_mul_T_zpow (g : HolomorphicNewform) (σ : SL(2, ℤ)) (j : ℤ) (n : ℕ) :
    ‖slashCoeff g (σ * ModularGroup.T ^ j) n‖ = ‖slashCoeff g σ n‖ := by
  rw [slashCoeff_mul_T_zpow, norm_mul, norm_pow]
  have : ‖cexp (2 * Real.pi * Complex.I * j / g.q)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [this, one_pow, one_mul]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
