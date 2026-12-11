module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.QExp
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Setup

import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Fiber

/-!
# The `M`-cusp data of a newform of level `p^c M`

Let `F` be a newform of level `N = p^c M`. For `σ ≡ Z (mod M)` with `σ` locally in `Γ₁(p^c)`
(`IsMLiftAt S c Z σ`), the function `F ∣ σ` is invariant under `T^M`, since `σ T^M σ⁻¹ ∈ Γ₁(N)`,
so it has an expansion of width `M`; that expansion depends only on `Z`, two such lifts differing
by an element of `Γ₁(N)`.
`cuspCoeff S F Z` is this expansion, read off the lift `liftM S Z`. For `g` itself
(`newformCuspCoeff`, level `q = p^a M`) it is the `p`-free part of the cusp coefficients.

## Main definitions

* `NebP S F c`: the nebentypus of `F` is trivial on the units `≡ 1 (mod p^c)` (used for the
  Atkin–Lehner operators in `Term.lean`).
* `cuspCoeff S F Z`: the width-`M` coefficients of `F ∣ σ` for any `M`-lift `σ` of `Z`.
* `newformCuspCoeff S Y`: `cuspCoeff` for `g`.

## Main results

* `hasQExp_cuspCoeff`: `F ∣ σ` has width-`M` expansion `cuspCoeff S F Z` for every `σ` with
  `IsMLiftAt S c Z σ`.
* `slashCoeff_liftM`: `cc g (liftM S Y) n = [p^a ∣ n] newformCuspCoeff S Y (n / p^a)`.
* `sum_mCell_conjD`, `sum_mCell_upperUnip`: the sums over `X_M(c')` are invariant under `conjD u`
  and under left multiplication by upper unipotents.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm Pointwise

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- The nebentypus of `F` (level `N`) factors through `(ℤ/p^c)ˣ`: trivial on `u ≡ 1 (mod p^c)`. -/
def NebP {N : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) (c : ℕ) : Prop :=
  ∀ u : (ZMod N)ˣ, (((u : ZMod N).val : ℕ) : ZMod (S.p ^ c)) = 1 → F.χ u = 1

/-- The width-`M` expansion of `F ∣ σ`, `σ ≡ Z (mod M)`, `σ ≡ 1 (mod p^L)`. -/
def cuspCoeff {N : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) (Z : SL(2, ZMod S.M)) : ℕ → ℂ :=
  qCoeff (⇑F.toCuspForm ∣[k] liftM S Z) S.M

/-! ### `M`-lifts and `Γ₁(p^c M)` -/

private theorem dvd_of_redZ_eq_one {n : ℕ} {ρ : SL(2, ℤ)} (h : redZ n ρ = 1) :
    (n : ℤ) ∣ ρ 0 0 - 1 ∧ (n : ℤ) ∣ ρ 0 1 ∧ (n : ℤ) ∣ ρ 1 0 ∧ (n : ℤ) ∣ ρ 1 1 - 1 := by
  have e : ∀ i j, ((ρ i j : ℤ) : ZMod n) = ((1 : SL(2, ZMod n)) i j) := fun i j => by
    rw [← h]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [e 0 0]; simp
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [e 0 1]; simp
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [e 1 0]; simp
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [e 1 1]; simp

private theorem mem_Gamma1_of_dvd {c : ℕ} {γ : SL(2, ℤ)}
    (h10 : (S.p : ℤ) ^ c ∣ γ 1 0) (h11 : (S.p : ℤ) ^ c ∣ γ 1 1 - 1)
    (h10' : (S.M : ℤ) ∣ γ 1 0) (h11' : (S.M : ℤ) ∣ γ 1 1 - 1) :
    γ ∈ Gamma1 (S.p ^ c * S.M) := by
  have hcop : IsCoprime ((S.p : ℤ) ^ c) (S.M : ℤ) := by
    have := S.coprime_pow_M c
    rw [← Nat.isCoprime_iff_coprime] at this
    exact_mod_cast this
  have hd : ∀ x : ℤ, (S.p : ℤ) ^ c ∣ x → (S.M : ℤ) ∣ x → ((S.p ^ c * S.M : ℕ) : ℤ) ∣ x :=
    fun x h1 h2 => by push_cast; exact hcop.mul_dvd h1 h2
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  have h00 : ∀ n : ℤ, n ∣ γ 1 0 → n ∣ γ 1 1 - 1 → n ∣ γ 0 0 - 1 := by
    intro n hn1 hn2
    have : γ 0 0 - 1 = γ 0 1 * γ 1 0 - γ 0 0 * (γ 1 1 - 1) := by linear_combination hdet
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hn1 _) (dvd_mul_of_dvd_right hn2 _)
  rw [Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩
  · have := hd _ (h00 _ h10 h11) (h00 _ h10' h11')
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this; push_cast at this
    exact sub_eq_zero.mp this
  · have := hd _ h11 h11'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this; push_cast at this
    exact sub_eq_zero.mp this
  · have := hd _ h10 h10'
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this

/-- Two `M`-lifts at `c` differ by an element of `Γ₁(p^c M)`. -/
private theorem mul_inv_mem_Gamma1 {c : ℕ} (hc : c ≤ S.L) {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)}
    (hσ : IsMLiftAt S c Z σ) : σ * (liftM S Z)⁻¹ ∈ Gamma1 (S.p ^ c * S.M) := by
  set ρ := liftM S Z
  obtain ⟨hZ, hσ10, hσ11⟩ := hσ
  obtain ⟨h00, h01, h10, h11⟩ := dvd_of_redZ_eq_one (redZ_liftM_p S Z)
  have hpc : ((S.p ^ S.L : ℕ) : ℤ) = (S.p : ℤ) ^ c * (S.p : ℤ) ^ (S.L - c) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' hc]
  rw [hpc] at h00 h01 h10 h11
  have hM : redZ S.M (σ * ρ⁻¹) = 1 := by
    rw [map_mul, map_inv, hZ, redZ_liftM, mul_inv_cancel]
  obtain ⟨-, -, hM10, hM11⟩ := dvd_of_redZ_eq_one hM
  have e10 : (σ * ρ⁻¹) 1 0 = σ 1 0 * ρ 1 1 - σ 1 1 * ρ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  have e11 : (σ * ρ⁻¹) 1 1 = - (σ 1 0 * ρ 0 1) + σ 1 1 * ρ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  refine mem_Gamma1_of_dvd S ?_ ?_ hM10 hM11
  · rw [e10]
    exact dvd_sub (dvd_mul_of_dvd_left hσ10 _) (dvd_mul_of_dvd_right (dvd_of_mul_right_dvd h10) _)
  · rw [e11]
    have : -(σ 1 0 * ρ 0 1) + σ 1 1 * ρ 0 0 - 1 =
        -(σ 1 0 * ρ 0 1) + σ 1 1 * (ρ 0 0 - 1) + (σ 1 1 - 1) := by ring
    rw [this]
    exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hσ10 _))
      (dvd_mul_of_dvd_right (dvd_of_mul_right_dvd h00) _)) hσ11

/-- `F ∣ σ` depends only on the class of the `M`-lift `σ`. -/
private theorem slash_eq_slash_liftM {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)}
    (hσ : IsMLiftAt S c Z σ) : ⇑F.toCuspForm ∣[k] σ = ⇑F.toCuspForm ∣[k] liftM S Z := by
  have hγ : σ * (liftM S Z)⁻¹ ∈ Gamma1 N := hN ▸ mul_inv_mem_Gamma1 S hc hσ
  have hF : ⇑F.toCuspForm ∣[k] (σ * (liftM S Z)⁻¹) = ⇑F.toCuspForm := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn F.toCuspForm _ ⟨_, hγ, rfl⟩
  calc ⇑F.toCuspForm ∣[k] σ = (⇑F.toCuspForm ∣[k] (σ * (liftM S Z)⁻¹)) ∣[k] liftM S Z := by
        rw [← SlashAction.slash_mul, inv_mul_cancel_right]
    _ = _ := by rw [hF]

/-- The conjugate `ρ T^M ρ⁻¹` of `T^M` by an `M`-lift `ρ ≡ 1 (mod p^L)` lies in `Γ₁(p^c M)`. -/
private theorem conj_T_pow_mem_Gamma1 {c : ℕ} (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) :
    liftM S Z * ModularGroup.T ^ (S.M : ℤ) * (liftM S Z)⁻¹ ∈ Gamma1 (S.p ^ c * S.M) := by
  set ρ := liftM S Z
  obtain ⟨-, -, h10, -⟩ := dvd_of_redZ_eq_one (redZ_liftM_p S Z)
  have hpc : ((S.p ^ S.L : ℕ) : ℤ) = (S.p : ℤ) ^ c * (S.p : ℤ) ^ (S.L - c) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' hc]
  rw [hpc] at h10
  have h10' := dvd_of_mul_right_dvd h10
  have hdet : ρ 0 0 * ρ 1 1 - ρ 0 1 * ρ 1 0 = 1 := by
    have := ρ.2; rw [Matrix.det_fin_two] at this; exact this
  have hT : ((ModularGroup.T ^ (S.M : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (S.M : ℤ); 0, 1] := ModularGroup.coe_T_zpow _
  have e10 : (ρ * ModularGroup.T ^ (S.M : ℤ) * ρ⁻¹) 1 0 = -(ρ 1 0 * ρ 1 0 * S.M) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have e11 : (ρ * ModularGroup.T ^ (S.M : ℤ) * ρ⁻¹) 1 1 - 1 = ρ 0 0 * ρ 1 0 * S.M := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  refine mem_Gamma1_of_dvd S ?_ ?_ ?_ ?_
  · rw [e10]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h10' _) _)
  · rw [e11]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h10' _) _
  · rw [e10]; exact dvd_neg.mpr (dvd_mul_left _ _)
  · rw [e11]; exact dvd_mul_left _ _

private theorem M_mem_strictPeriods {N c : ℕ} (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L)
    (Z : SL(2, ZMod S.M)) :
    (S.M : ℝ) ∈ (ConjAct.toConjAct (mapGL ℝ (liftM S Z))⁻¹ •
      ((Gamma1 N).map (mapGL ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  have hT : Matrix.GeneralLinearGroup.upperRightHom (S.M : ℝ) =
      mapGL ℝ (ModularGroup.T ^ (S.M : ℤ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hT, ← map_inv, ← map_mul, ← map_mul]
  exact ⟨_, hN ▸ conj_T_pow_mem_Gamma1 S hc Z, rfl⟩

/-- The width-`M` expansion of `F ∣ liftM S Z`, as the `q`-expansion of a translated cusp form. -/
private theorem hasQExp_liftM {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) :
    HasQExp (⇑F.toCuspForm ∣[k] liftM S Z) S.M
      (fun n => (qExpansion (S.M : ℝ) (CuspForm.translate F.toCuspForm
        (mapGL ℝ (liftM S Z)))).coeff n) := by
  intro τ
  have hM : (0 : ℝ) < S.M := by exact_mod_cast NeZero.pos S.M
  have hΓ := M_mem_strictPeriods S hN hc Z
  have : Fact (IsCusp OnePoint.infty (ConjAct.toConjAct (mapGL ℝ (liftM S Z))⁻¹ •
      ((Gamma1 N).map (mapGL ℝ)))) := ⟨Subgroup.isCusp_of_mem_strictPeriods hM hΓ⟩
  have h := ModularForm.hasSum_qExpansion (f := CuspForm.translate F.toCuspForm
    (mapGL ℝ (liftM S Z))) hM hΓ τ
  rw [CuspForm.coe_translate] at h
  exact h

/-- Uniqueness of width-`M` coefficients, via `qExpansion_coeff_unique`. -/
private theorem qCoeff_eq_of_hasQExp {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) {d : ℕ → ℂ}
    (hd : HasQExp (⇑F.toCuspForm ∣[k] liftM S Z) S.M d) :
    d = fun n => (qExpansion (S.M : ℝ) (CuspForm.translate F.toCuspForm
        (mapGL ℝ (liftM S Z)))).coeff n := by
  have hM : (0 : ℝ) < S.M := by exact_mod_cast NeZero.pos S.M
  funext n
  refine ModularFormClass.qExpansion_coeff_unique (f := CuspForm.translate F.toCuspForm
    (mapGL ℝ (liftM S Z))) hM (M_mem_strictPeriods S hN hc Z) (fun τ => ?_) n
  have := hd τ
  rw [CuspForm.coe_translate]
  simp only [smul_eq_mul]
  exact this

private theorem cuspCoeff_eq {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) :
    cuspCoeff S F Z = fun n => (qExpansion (S.M : ℝ) (CuspForm.translate F.toCuspForm
        (mapGL ℝ (liftM S Z)))).coeff n := by
  have hex : ∃ d, HasQExp (⇑F.toCuspForm ∣[k] liftM S Z) S.M d := ⟨_, hasQExp_liftM S F hN hc Z⟩
  rw [cuspCoeff, qCoeff, dite_eq_left_of_eq_true (eq_true hex)]
  exact qCoeff_eq_of_hasQExp S F hN hc Z hex.choose_spec

/-- `F ∣ σ` has width-`M` expansion `cuspCoeff S F Z` for every `σ` with `IsMLiftAt S c Z σ`. -/
theorem hasQExp_cuspCoeff {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) (hN : N = S.p ^ c * S.M)
    (hc : c ≤ S.L) {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)}
    (hσ : IsMLiftAt S c Z σ) : HasQExp (⇑F.toCuspForm ∣[k] σ) S.M (cuspCoeff S F Z) := by
  rw [slash_eq_slash_liftM S F hN hc hσ, cuspCoeff_eq S F hN hc Z]
  exact hasQExp_liftM S F hN hc Z

/-- The constant term of the `M`-cusp data of a cusp form vanishes. -/
theorem cuspCoeff_zero {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) (hN : N = S.p ^ c * S.M)
    (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) : cuspCoeff S F Z 0 = 0 := by
  have hM : (0 : ℝ) < S.M := by exact_mod_cast NeZero.pos S.M
  rw [cuspCoeff_eq S F hN hc Z]
  exact CuspFormClass.qExpansion_coeff_zero _ hM (M_mem_strictPeriods S hN hc Z)

/-- The `M`-cusp data of `g`. -/
abbrev newformCuspCoeff (Y : SL(2, ZMod S.M)) : ℕ → ℂ := cuspCoeff S (toNewform g) Y

/-- The width-`q` coefficients of `g ∣ liftM S Y` are the `M`-cusp data, spread by `p^a`. -/
theorem slashCoeff_liftM (Y : SL(2, ZMod S.M)) (n : ℕ) :
    Hecke.slashCoeff g (liftM S Y) n = spread (S.p ^ S.a) (newformCuspCoeff S Y) n := by
  have hc : S.a ≤ S.L := by unfold Setup.L; omega
  have h := hasQExp_liftM S (toNewform g) S.hqM hc Y
  rw [← cuspCoeff_eq S (toNewform g) S.hqM hc Y] at h
  refine (Hecke.slashCoeff_unique g (liftM S Y) (fun τ => ?_) n).symm
  set d := S.p ^ S.a
  have hd : 0 < d := pow_pos S.hp.pos _
  have hq : (g.q : ℝ) = (d : ℝ) * S.M := by rw [S.hqM]; push_cast [d]; rfl
  have hpow : ∀ m : ℕ, Function.Periodic.qParam (g.q : ℝ) τ ^ (d * m) =
      Function.Periodic.qParam (S.M : ℝ) τ ^ m := by
    intro m
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hM' : ((S.M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne S.M
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, hq]
    congr 1
    push_cast
    field_simp
  have hinj : Function.Injective (fun m : ℕ => d * m) := fun m m' h =>
    Nat.eq_of_mul_eq_mul_left hd h
  rw [← hinj.hasSum_iff]
  · convert h τ using 1
    swap
    · rfl
    funext m
    simp only [Function.comp_apply, spread, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hd, hpow, newformCuspCoeff]
  · intro n hn
    have : ¬ d ∣ n := by
      rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
    simp [spread, this]

/-- Sums over `X_M(c')` are invariant under `conjD u`. -/
theorem sum_mCell_conjD (u : (ZMod S.M)ˣ) (c' : ℕ) (f : SL(2, ZMod S.M) → ℝ) :
    ∑ Y ∈ mCell S c', f (Hecke.conjD u Y) = ∑ Y ∈ mCell S c', f Y := by
  classical
  convert Local.Exact.sum_conjD u c' f using 2 <;> (ext Y; simp [mCell])

/-- Sums over `X_M(c')` are invariant under left multiplication by `[[1, t], [0, 1]]`. -/
theorem sum_mCell_upperUnip (t : ZMod S.M) (c' : ℕ) (f : SL(2, ZMod S.M) → ℝ) :
    ∑ Y ∈ mCell S c', f (upperUnip t * Y) = ∑ Y ∈ mCell S c', f Y := by
  have h10 : ∀ (s : ZMod S.M) (Y : SL(2, ZMod S.M)), (upperUnip s * Y) 1 0 = Y 1 0 := by
    intro s Y
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [upperUnip, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : ∀ (s : ZMod S.M) (Y : SL(2, ZMod S.M)), upperUnip (-s) * (upperUnip s * Y) = Y := by
    intro s Y
    rw [← mul_assoc]
    convert one_mul Y
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [upperUnip, Matrix.mul_apply, Fin.sum_univ_two]
  refine Finset.sum_nbij' (upperUnip t * ·) (upperUnip (-t) * ·) (fun Y hY => ?_)
    (fun Y hY => ?_) (fun Y _ => hinv t Y) (fun Y _ => ?_) (fun Y _ => rfl)
  · simp only [mCell, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    rw [h10, hY]
  · simp only [mCell, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    rw [h10, hY]
  · simpa using hinv (-t) Y

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
