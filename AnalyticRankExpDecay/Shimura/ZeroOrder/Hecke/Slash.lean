module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Infinity
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Lift

import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount

/-!
# The Hecke relation at a cusp

For `x ∈ SL₂(ℤ/q)` let `A x n = slashCoeff g (lift x) n` be the coefficients of `g` at the cusp `x`
(`slashCoeffMod`). For a prime `ℓ ∤ q` with `u = ℓ mod q`,

`a(ℓ) A x m = A (conjD u x) (ℓ m) + ℓ^{k-1} [ℓ ∣ m] A (conjD u⁻¹ x) (m/ℓ)`.

To prove it, pick a lift `σ ≡ 1 (mod ℓ)` of `x` (`exists_lift_one_mod`). Then `α_∞ σ = γ_∞ α_∞`
and `α_j σ = γ_j α_j` with `γ_∞, γ_j ∈ SL₂(ℤ)` reducing to `conjD u⁻¹ x` and `conjD u x`. Slashing
`hecke_slash` by `σ` and comparing the width-`q` expansions (`slashCoeff_unique`) gives the
relation.

## Main definitions

* `lift`: a lift `SL₂(ℤ/q) → SL₂(ℤ)`.
* `slashCoeffMod`: the coefficients `slashCoeff g (lift x)` as a function of `x ∈ SL₂(ℤ/q)`.

## Main results

* `slashCoeff_eq_slashCoeffMod`: `slashCoeff g σ = slashCoeffMod g (reductionHom g σ)`.
* `slashCoeffMod_hecke`: the Hecke relation above.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- A lift `SL₂(ℤ/q) → SL₂(ℤ)`. -/
def lift (g : HolomorphicNewform) (x : SL(2, ZMod g.q)) : SL(2, ℤ) :=
  (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := g.q) x).choose

theorem reductionHom_lift (g : HolomorphicNewform) (x : SL(2, ZMod g.q)) : reductionHom g
    (lift g x) = x :=
  (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := g.q) x).choose_spec

/-- The coefficients as a function of `x ∈ SL₂(ℤ/q)`. -/
def slashCoeffMod (g : HolomorphicNewform) (x : SL(2, ZMod g.q)) (n : ℕ) : ℂ :=
    slashCoeff g (lift g x) n

/-- `slashCoeff g σ` through the reduction of `σ`. -/
theorem slashCoeff_eq_slashCoeffMod (g : HolomorphicNewform) (σ : SL(2, ℤ)) : slashCoeff g σ =
    slashCoeffMod g (reductionHom g σ) :=
  slashCoeff_eq_of_reductionHom_eq g (reductionHom_lift g _).symm

/-- `ℓ` as a unit modulo `q`. -/
def unitOf (g : HolomorphicNewform) {ℓ : ℕ} (hℓq : Nat.Coprime ℓ g.q) : (ZMod g.q)ˣ :=
  ZMod.unitOfCoprime ℓ hℓq

theorem qParam_q_αInf (g : HolomorphicNewform) (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : ℍ) :
    Function.Periodic.qParam (g.q : ℝ) ((αInf ℓ hℓ • τ : ℍ) : ℂ) =
      Function.Periodic.qParam (g.q : ℝ) τ ^ ℓ := by
  rw [coe_αInf_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; ring

theorem sum_qParam_q_αFin (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : 0 < ℓ) (τ : ℍ) (n : ℕ) :
    ∑ j ∈ Finset.range ℓ, Function.Periodic.qParam (g.q : ℝ) ((αFin g.q ℓ hℓ j • τ : ℍ) : ℂ) ^ n =
      if ℓ ∣ n then (ℓ : ℂ) * Function.Periodic.qParam (g.q : ℝ) τ ^ (n / ℓ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hq0 : (g.q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g.q
  have hterm : ∀ j ∈ Finset.range ℓ,
      Function.Periodic.qParam (g.q : ℝ) ((αFin g.q ℓ hℓ j • τ : ℍ) : ℂ) ^ n =
        cexp (2 * Real.pi * Complex.I * n * τ / (g.q * ℓ)) *
          cexp (2 * Real.pi * Complex.I * j * (n : ℤ) / ℓ) := by
    intro j _
    rw [coe_αFin_smul]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, CuspDirichlet.sum_exp_orthogonality hℓ]
  by_cases h : ℓ ∣ n
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hℓ]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h, mul_zero]

/-- **The Hecke relation at a cusp**:
`a(ℓ) A x m = A (conjD u x) (ℓ m) + ℓ^{k-1} [ℓ ∣ m] A (conjD u⁻¹ x) (m/ℓ)`. -/
theorem slashCoeffMod_hecke (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ g.q)
    (x : SL(2, ZMod g.q)) (m : ℕ) :
    aCoef g ℓ * slashCoeffMod g x m =
      slashCoeffMod g (conjD (unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq)) x) (ℓ * m) +
        (ℓ : ℂ) ^ (g.k - 1) * (if ℓ ∣ m then
          slashCoeffMod g (conjD (unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq))⁻¹ x)
              (m / ℓ)
          else 0) := by
  set u := unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq) with hu
  have hℓ0 : 0 < ℓ := hℓ.pos
  obtain ⟨σ, hσx, hσℓ⟩ := exists_lift_one_mod g
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq)) x
  -- `σ ≡ 1 (mod ℓ)`
  have hdvd : ∀ i j : Fin 2, (ℓ : ℤ) ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hσℓ i j
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨b', hb'⟩ : (ℓ : ℤ) ∣ σ 0 1 := by simpa using hdvd 0 1
  obtain ⟨c', hc'⟩ : (ℓ : ℤ) ∣ σ 1 0 := by simpa using hdvd 1 0
  obtain ⟨e, he⟩ : (ℓ : ℤ) ∣ σ 1 1 - σ 0 0 := by
    have h1 := hdvd 0 0; have h2 := hdvd 1 1
    simp only [Fin.isValue, one_apply_eq] at h1 h2
    have := dvd_sub h2 h1
    simpa using this
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rwa [Matrix.det_fin_two] at this
  -- the matrices `γ_∞`, `γ_j`
  let γI : SL(2, ℤ) := ⟨!![σ 0 0, ℓ * σ 0 1; c', σ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdetσ; linear_combination hdetσ⟩
  let γF : ℕ → SL(2, ℤ) := fun j => ⟨!![σ 0 0 + g.q * j * σ 1 0,
    b' + g.q * j * e - g.q ^ 2 * j ^ 2 * c'; ℓ * σ 1 0, σ 1 1 - g.q * j * σ 1 0], by
    rw [Matrix.det_fin_two_of]
    have he' : σ 1 1 = σ 0 0 + ℓ * e := by linear_combination he
    rw [hb', hc', he'] at hdetσ
    rw [hc', he']
    linear_combination hdetσ⟩
  -- the matrix identities in `GL₂(ℝ)`
  have hco : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) := fun A i j => rfl
  have hI : αInf ℓ hℓ0 * (σ : GL (Fin 2) ℝ) = (γI : GL (Fin 2) ℝ) * αInf ℓ hℓ0 := by
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco]
    fin_cases i <;> fin_cases j <;>
      simp [αInf, γI, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        hc'] <;> ring
  have hF : ∀ j, αFin g.q ℓ hℓ0 j * (σ : GL (Fin 2) ℝ) =
      (γF j : GL (Fin 2) ℝ) * αFin g.q ℓ hℓ0 j := by
    intro j
    have he' : (σ 1 1 : ℝ) = σ 0 0 + ℓ * e := by
      exact_mod_cast (by linear_combination he : σ 1 1 = σ 0 0 + ℓ * e)
    have hb'' : (σ 0 1 : ℝ) = ℓ * b' := by exact_mod_cast hb'
    have hc'' : (σ 1 0 : ℝ) = ℓ * c' := by exact_mod_cast hc'
    ext i k
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco]
    fin_cases i <;> fin_cases k <;>
      simp [αFin, γF, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        ] <;>
      simp only [he', hb'', hc''] <;> ring
  -- reductions modulo `q`
  have huℓ : (u : ZMod g.q) = ℓ := ZMod.coe_unitOfCoprime _ _
  have huinv : ((u⁻¹ : (ZMod g.q)ˣ) : ZMod g.q) * ℓ = 1 := by rw [← huℓ]; exact u.inv_mul
  have hx : ∀ i j, x i j = ((σ i j : ℤ) : ZMod g.q) := by
    intro i j; rw [← hσx]; rfl
  set v : ZMod g.q := ((u⁻¹ : (ZMod g.q)ˣ) : ZMod g.q) with hv
  have hbq : ((σ 0 1 : ℤ) : ZMod g.q) = ℓ * b' := by rw [hb']; push_cast; ring
  have hcq : ((σ 1 0 : ℤ) : ZMod g.q) = ℓ * c' := by rw [hc']; push_cast; ring
  have hred_apply : ∀ (A : SL(2, ℤ)) (i j : Fin 2), (reductionHom g A) i j =
      ((A i j : ℤ) : ZMod g.q) :=
    fun _ _ _ => rfl
  have hredF : ∀ j, reductionHom g (γF j) = conjD u x := by
    intro j
    ext i k
    rw [hred_apply]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul, add_zero, sub_zero, conjD_apply, hx, huℓ, γF] <;>
      first
      | ring1
      | (linear_combination (-(b' : ZMod g.q)) * huinv - v * hbq)
  have hredI : reductionHom g γI = conjD u⁻¹ x := by
    ext i k
    rw [hred_apply]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, Int.cast_mul, Int.cast_natCast, conjD_apply, hx, inv_inv,
          huℓ, γI] <;>
      first
      | ring1
      | (linear_combination (-(c' : ZMod g.q)) * huinv - v * hcq)
  -- the slashed Hecke relation
  set F := ⇑g.f
  set k : ℤ := (g.k : ℤ)
  have hslash : aCoef g ℓ • (F ∣[k] σ) = (F ∣[k] γI) ∣[k] αInf ℓ hℓ0 +
      ∑ j ∈ Finset.range ℓ, (F ∣[k] γF 0) ∣[k] αFin g.q ℓ hℓ0 j := by
    have h := congrArg (fun G => G ∣[k] σ) (hecke_slash g hℓ hℓq)
    simp only [ModularForm.SL_smul_slash, SlashAction.add_slash, SlashAction.sum_slash] at h
    rw [h]
    congr 1
    · rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hI, SlashAction.slash_mul,
        ← ModularForm.SL_slash]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hF j, SlashAction.slash_mul,
        ← ModularForm.SL_slash, slash_eq_of_reductionHom_eq g ((hredF j).trans (hredF 0).symm)]
  -- compare expansions
  have hinj : Function.Injective (fun m : ℕ => ℓ * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hℓ0 h
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have key : ∀ τ : ℍ, HasSum
      (fun m => ((ℓ : ℂ) ^ (k - 1) * (if ℓ ∣ m then slashCoeff g γI (m / ℓ) else 0) +
      slashCoeff g (γF 0) (ℓ * m)) * Function.Periodic.qParam (g.q : ℝ) τ ^ m)
      (aCoef g ℓ * (F ∣[k] σ) τ) := by
    intro τ
    set Q := Function.Periodic.qParam (g.q : ℝ) (τ : ℂ)
    have HI : HasSum (fun m => (if ℓ ∣ m then slashCoeff g γI (m / ℓ) else 0) * Q ^ m)
        ((F ∣[k] γI) (αInf ℓ hℓ0 • τ)) := by
      have h := hasSum_slashCoeff g γI (αInf ℓ hℓ0 • τ)
      rw [qParam_q_αInf] at h
      rw [← hinj.hasSum_iff]
      · convert h using 1
        funext m
        simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hℓ0]
        rw [← pow_mul, mul_comm ℓ m]
      · intro y hy
        have : ¬ ℓ ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
        simp [this]
    have HF : HasSum (fun m => (ℓ : ℂ) * slashCoeff g (γF 0) (ℓ * m) * Q ^ m)
        (∑ j ∈ Finset.range ℓ, (F ∣[k] γF 0) (αFin g.q ℓ hℓ0 j • τ)) := by
      have h := hasSum_sum (s := Finset.range ℓ)
        (fun j _ => hasSum_slashCoeff g (γF 0) (αFin g.q ℓ hℓ0 j • τ))
      simp only [← Finset.mul_sum, sum_qParam_q_αFin g hℓ0 τ] at h
      rw [← hinj.hasSum_iff] at h
      · convert h using 1
        funext m
        simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hℓ0]
        ring
      · intro y hy
        have : ¬ ℓ ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
        simp [this]
    have H := (HI.mul_left ((ℓ : ℂ) ^ (k - 1))).add (HF.mul_left (ℓ : ℂ)⁻¹)
    have hval := congrFun hslash τ
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, slash_αInf_apply,
      slash_αFin_apply] at hval
    rw [hval, ← Finset.mul_sum]
    convert H using 1
    funext m
    field_simp
  -- uniqueness
  have hcoef : ∀ n, aCoef g ℓ * slashCoeff g σ n = (ℓ : ℂ) ^ (k - 1) *
      (if ℓ ∣ n then slashCoeff g γI (n / ℓ) else 0) + slashCoeff g (γF 0) (ℓ * n) := by
    intro n
    have := slashCoeff_unique g σ (c := fun m => ((ℓ : ℂ) ^ (k - 1) *
        (if ℓ ∣ m then slashCoeff g γI (m / ℓ) else 0) + slashCoeff g (γF 0) (ℓ * m)) +
            (1 - aCoef g ℓ) * slashCoeff g σ m)
      (fun τ => by
        have h2 := (key τ).add ((hasSum_slashCoeff g σ τ).mul_left (1 - aCoef g ℓ))
        convert h2 using 1
        · funext m; ring
        · ring) n
    linear_combination -this
  have hk : ((ℓ : ℂ) ^ (k - 1)) = (ℓ : ℂ) ^ (g.k - 1) := by
    rw [← zpow_natCast]; congr 1
    have := g.two_le_k; push_cast [Nat.cast_sub (show 1 ≤ g.k by omega)]; ring
  have h1 := hcoef m
  rw [slashCoeff_eq_slashCoeffMod g σ, hσx, slashCoeff_eq_slashCoeffMod g γI, hredI,
      slashCoeff_eq_slashCoeffMod g (γF 0), hredF 0, hk] at h1
  rw [h1]
  split_ifs <;> ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
