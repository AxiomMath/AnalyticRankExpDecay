module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Slash
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Setup

import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Slash

/-!
# The cusp sums in `p`- and `M`-coordinates

By the Chinese remainder theorem `SL₂(ℤ/q) = SL₂(ℤ/p^a) × SL₂(ℤ/M)`, and `gcd(x₁₀, q)` is the
product of its `p`- and `M`-parts. The element `x = (x_p, Y)` is represented by
`liftP x_p · liftM Y`, so the sums of `‖A(x, n)‖²` over the `x` with `gcd(x₁₀, q) = p^b c'` become
double sums over `X_p(b) × X_M(c')`. The summand is invariant under left multiplication of `x_p`
by an upper-triangular matrix (the product then differs by an element of `Γ₀(q)` modulo `q`), and
under right multiplication by `[[1, d], [0, 1]]` up to a phase. This generalizes the case `a = 1`
of `Local/Exact/Fiber.lean`.

## Main results

* `sum_slashCoeffMod_split`: the cusp sum as a sum over `X_p(b) × X_M(c')`.
* `slashCoeff_liftP_mul_left`: invariance under upper-triangular matrices on the left.
* `norm_slashCoeff_liftP_mul_upperUnip`: invariance of `‖cc‖` under upper unipotents on the right.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

private theorem pa_dvd_q : S.p ^ S.a ∣ g.q := ⟨S.M, S.hqM⟩

private theorem M_dvd_q : S.M ∣ g.q := ⟨S.p ^ S.a, by rw [S.hqM, mul_comm]⟩

/-- The `p`-part `SL₂(ℤ/q) → SL₂(ℤ/p^a)`. -/
private def chiP : SL(2, ZMod g.q) →* SL(2, ZMod (S.p ^ S.a)) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (pa_dvd_q S) (ZMod (S.p ^ S.a)))

/-- The `M`-part `SL₂(ℤ/q) → SL₂(ℤ/M)`. -/
private def psiM : SL(2, ZMod g.q) →* SL(2, ZMod S.M) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (M_dvd_q S) (ZMod S.M))

private theorem chiP_reductionHom (σ : SL(2, ℤ)) : chiP S (Hecke.reductionHom g σ) = redZ
    (S.p ^ S.a) σ := by
  ext i j
  simp [chiP, Hecke.reductionHom]

private theorem psiM_reductionHom (σ : SL(2, ℤ)) : psiM S (Hecke.reductionHom g σ) = redZ S.M
    σ := by
  ext i j
  simp [psiM, Hecke.reductionHom]

private theorem redZ_liftM_pa (Y : SL(2, ZMod S.M)) : redZ (S.p ^ S.a) (liftM S Y) = 1 := by
  have hdvd : S.p ^ S.a ∣ S.p ^ S.L := pow_dvd_pow _ (by unfold Setup.L; omega)
  have h : redZ (S.p ^ S.a) (liftM S Y) =
      Matrix.SpecialLinearGroup.map (ZMod.castHom hdvd _) (redZ (S.p ^ S.L) (liftM S Y)) := by
    ext i j
    simp
  rw [h, redZ_liftM_p, map_one]

private theorem eq_of_casts {z w : ZMod g.q}
    (h1 : ZMod.castHom (pa_dvd_q S) (ZMod (S.p ^ S.a)) z =
      ZMod.castHom (pa_dvd_q S) (ZMod (S.p ^ S.a)) w)
    (h2 : ZMod.castHom (M_dvd_q S) (ZMod S.M) z = ZMod.castHom (M_dvd_q S) (ZMod S.M) w) :
    z = w := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff] at h1 h2
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (S.coprime_pow_M S.a)).mp ⟨h1, h2⟩
  rw [← S.hqM] at h
  apply ZMod.val_injective
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt z), Nat.mod_eq_of_lt (ZMod.val_lt w)] at h
  exact h

private theorem eq_of_chiP_psiM {x y : SL(2, ZMod g.q)} (h1 : chiP S x = chiP S y)
    (h2 : psiM S x = psiM S y) : x = y := by
  ext i j
  apply eq_of_casts S
  · exact congrArg (fun z : SL(2, ZMod (S.p ^ S.a)) => z i j) h1
  · exact congrArg (fun z : SL(2, ZMod S.M) => z i j) h2

private theorem chiP_lift (xp : SL(2, ZMod (S.p ^ S.a))) (Y : SL(2, ZMod S.M)) :
    chiP S (Hecke.reductionHom g (liftP S xp * liftM S Y)) = xp := by
  rw [chiP_reductionHom, map_mul, redZ_liftP, redZ_liftM_pa, mul_one]

private theorem psiM_lift (xp : SL(2, ZMod (S.p ^ S.a))) (Y : SL(2, ZMod S.M)) :
    psiM S (Hecke.reductionHom g (liftP S xp * liftM S Y)) = Y := by
  rw [psiM_reductionHom, map_mul, redZ_liftP_M, redZ_liftM, one_mul]

private theorem reductionHom_lift_chiP_psiM (x : SL(2, ZMod g.q)) :
    Hecke.reductionHom g (liftP S (chiP S x) * liftM S (psiM S x)) = x :=
  eq_of_chiP_psiM S (chiP_lift S _ _) (psiM_lift S _ _)

/-- `cc g σ' = cc g σ` when `σ' σ⁻¹` is lower-left `0` modulo `p^a` and modulo `M`. -/
private theorem slashCoeff_eq_of_local {σ σ' : SL(2, ℤ)}
    (h1 : redZ (S.p ^ S.a) (σ' * σ⁻¹) 1 0 = 0) (h2 : redZ S.M (σ' * σ⁻¹) 1 0 = 0) :
    Hecke.slashCoeff g σ' = Hecke.slashCoeff g σ := by
  apply Local.Exact.slashCoeff_eq_of_dvd
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  rw [S.hqM]
  push_cast at h1 ⊢
  exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr (S.coprime_pow_M S.a)) h1 h2

private theorem gcd_val_iff (x : SL(2, ZMod g.q)) {b c' : ℕ} (hb : b ≤ S.a) (hc' : c' ∣ S.M) :
    Nat.gcd (x 1 0).val g.q = S.p ^ b * c' ↔
      Nat.gcd (chiP S x 1 0).val (S.p ^ S.a) = S.p ^ b ∧
        Nat.gcd (psiM S x 1 0).val S.M = c' := by
  set v := (x 1 0).val
  have hchi : (chiP S x 1 0).val = v % (S.p ^ S.a) := by
    change ((ZMod.castHom (pa_dvd_q S) (ZMod (S.p ^ S.a))) (x 1 0)).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hpsi : (psiM S x 1 0).val = v % S.M := by
    change ((ZMod.castHom (M_dvd_q S) (ZMod S.M)) (x 1 0)).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hchi, hpsi, ← Nat.gcd_rec, ← Nat.gcd_rec, Nat.gcd_comm (S.p ^ S.a) v, Nat.gcd_comm S.M v]
  have hsplit : Nat.gcd v g.q = Nat.gcd v (S.p ^ S.a) * Nat.gcd v S.M := by
    rw [S.hqM]; exact Nat.Coprime.gcd_mul v (S.coprime_pow_M S.a)
  have hcop' : Nat.Coprime c' (S.p ^ S.a) :=
    (Nat.Coprime.coprime_dvd_right hc' (S.coprime_pow_M S.a)).symm
  have hcopb : Nat.Coprime (S.p ^ b) S.M := S.coprime_pow_M b
  constructor
  · intro h
    have e1 : Nat.gcd v (S.p ^ S.a) = Nat.gcd (Nat.gcd v g.q) (S.p ^ S.a) := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right (pa_dvd_q S)]
    have e2 : Nat.gcd v S.M = Nat.gcd (Nat.gcd v g.q) S.M := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right (M_dvd_q S)]
    rw [e1, e2, h]
    refine ⟨?_, ?_⟩
    · rw [Nat.Coprime.gcd_mul_right_cancel _ hcop']
      exact Nat.gcd_eq_left (pow_dvd_pow _ hb)
    · rw [Nat.Coprime.gcd_mul_left_cancel _ hcopb]
      exact Nat.gcd_eq_left hc'
  · rintro ⟨h1, h2⟩
    rw [hsplit, h1, h2]

open Classical in
/-- The cusp sum over `gcd(x₁₀, q) = p^b c'` as a double sum over `X_p(b) × X_M(c')`. -/
theorem sum_slashCoeffMod_split {b c' : ℕ} (hb : b ≤ S.a) (hc' : c' ∣ S.M) (n : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = S.p ^ b * c'),
        ‖Hecke.slashCoeffMod g x n‖ ^ 2 =
      ∑ xp ∈ pCell S b, ∑ Y ∈ mCell S c', ‖Hecke.slashCoeff g (liftP S xp * liftM S Y) n‖ ^ 2 := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (chiP S x, psiM S x))
    (fun z => Hecke.reductionHom g (liftP S z.1 * liftM S z.2)) (fun x hx => ?_) (fun z hz => ?_)
    (fun x _ => reductionHom_lift_chiP_psiM S x) (fun z _ => ?_) (fun x _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, pCell, mCell]
      at hx ⊢
    exact (gcd_val_iff S x hb hc').mp hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, pCell, mCell]
      at hz ⊢
    rw [gcd_val_iff S _ hb hc', chiP_lift, psiM_lift]
    exact hz
  · simp only [chiP_lift, psiM_lift]
  · simp only
    unfold Hecke.slashCoeffMod
    rw [Hecke.slashCoeff_eq_of_reductionHom_eq g
        (by rw [Hecke.reductionHom_lift, reductionHom_lift_chiP_psiM S x] :
      Hecke.reductionHom g (Hecke.lift g x) = Hecke.reductionHom g
          (liftP S (chiP S x) * liftM S (psiM S x)))]

/-- `cc g` is invariant under left multiplication of the `p`-coordinate by an upper-triangular
matrix. -/
theorem slashCoeff_liftP_mul_left (x γ : SL(2, ZMod (S.p ^ S.a))) (hγ : γ 1 0 = 0)
    (Y : SL(2, ZMod S.M)) :
    Hecke.slashCoeff g (liftP S (γ * x) * liftM S Y) = Hecke.slashCoeff g
        (liftP S x * liftM S Y) := by
  have e : liftP S (γ * x) * liftM S Y * (liftP S x * liftM S Y)⁻¹ =
      liftP S (γ * x) * (liftP S x)⁻¹ := by group
  apply slashCoeff_eq_of_local S
  · rw [e, map_mul, map_inv, redZ_liftP, redZ_liftP, mul_inv_cancel_right, hγ]
  · rw [e, map_mul, map_inv, redZ_liftP_M, redZ_liftP_M, mul_inv_cancel]
    simp

/-- `‖cc g‖` is invariant under right multiplication of the `p`-coordinate by an upper unipotent. -/
theorem norm_slashCoeff_liftP_mul_upperUnip (x : SL(2, ZMod (S.p ^ S.a))) (d : ZMod (S.p ^ S.a))
    (Y : SL(2, ZMod S.M)) (n : ℕ) :
    ‖Hecke.slashCoeff g (liftP S (x * upperUnip d) * liftM S Y) n‖ =
      ‖Hecke.slashCoeff g (liftP S x * liftM S Y) n‖ := by
  obtain ⟨j, hjp, hjM⟩ : ∃ j : ℤ, ((j : ℤ) : ZMod (S.p ^ S.a)) = d ∧ ((j : ℤ) : ZMod S.M) = 0 := by
    refine ⟨(S.M : ℤ) * ((d * (S.M : ZMod (S.p ^ S.a))⁻¹).val : ℤ), ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_val, ZMod.cast_id', id, mul_comm, mul_assoc,
        ZMod.inv_mul_of_unit _ ?_, mul_one]
      exact (ZMod.unitOfCoprime S.M (S.coprime_pow_M S.a).symm).isUnit
    · push_cast; simp
  have hT : redZ (S.p ^ S.a) (ModularGroup.T ^ j) = upperUnip d := by
    ext i k
    simp only [Matrix.SpecialLinearGroup.map_apply_coe,
      ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases k <;> simp [upperUnip, hjp]
  have hTM : redZ S.M (ModularGroup.T ^ j) = 1 := by
    ext i k
    simp only [Matrix.SpecialLinearGroup.map_apply_coe,
      ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases k <;> simp [hjM]
  rw [← Hecke.norm_slashCoeff_mul_T_zpow g (liftP S x * liftM S Y) j n]
  have key : Hecke.slashCoeff g (liftP S (x * upperUnip d) * liftM S Y) =
      Hecke.slashCoeff g (liftP S x * liftM S Y * ModularGroup.T ^ j) :=
          slashCoeff_eq_of_local S ?_ ?_
  · rw [key]
  · simp only [map_mul, map_inv]
    rw [redZ_liftP, redZ_liftP, redZ_liftM_pa, hT]
    simp
  · simp only [map_mul, map_inv]
    rw [redZ_liftP_M, redZ_liftP_M, redZ_liftM, hTM]
    simp

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
