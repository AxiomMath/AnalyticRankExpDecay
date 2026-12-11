module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.SlashActions

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix

import TauCeti.NumberTheory.ModularForms.Basic
import Mathlib.Tactic.TypeStar

/-!
# The Fricke involution on a twist by a primitive real character

For a `Γ₀(N)`-invariant function `φ` with `𝒲_N φ = η φ` and a primitive real Dirichlet character
`ψ` modulo `D` prime to `N`, the twist `φ ⊗ ψ = D⁻¹ ∑ₐ 𝓕ψ(a) φ(· + a/D)` satisfies
`𝒲_{N D²} (φ ⊗ ψ) = η ψ(-N) (φ ⊗ ψ)`. The matrix identity behind it is
`[1, a/D; 0, 1] W_{N D²} = W_N γ (D · 1) [1, b/D; 0, 1]` with `γ ∈ Γ₀(N)` and `a b N ≡ -1 (mod D)`;
the Gauss sum `𝓕ψ = τ(ψ) ψ(-·)` of a primitive character turns the reindexing `a ↦ b` into the
factor `ψ(-N)`.

## Main results

* `upperRight_mul_frickeGL`: the matrix identity.
* `twistSum`: the twist sum `D⁻¹ ∑ₐ 𝓕ψ(a) φ(τ + a/D)`.
* `fricke_twistSum`: `𝒲_{N D²} (φ ⊗ ψ) = η ψ(-N) (φ ⊗ ψ)`.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 7 (twisting automorphic forms).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan 11, Iwanami Shoten and Princeton University Press, 1971, Prop. 3.64.
-/

@[expose] public section

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup

open Matrix.GeneralLinearGroup (upperRightHom)

open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay

theorem upperRight_mul_frickeGL {N D : ℕ} [NeZero N] [NeZero D] (a' b' : ℕ) (w : ℤ)
    (hw : (D : ℤ) * w = a' * b' * N + 1) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧
      upperRightHom ((a' : ℝ) / D) * TauCeti.frickeGL ℝ (N * D * D) =
        TauCeti.frickeGL ℝ N * mapGL ℝ γ *
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (D : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne D))) *
          upperRightHom ((b' : ℝ) / D) := by
  let γ : SL(2, ℤ) := ⟨!![(D : ℤ), -(b' : ℤ); -((a' : ℤ) * N), w], by
    rw [Matrix.det_fin_two_of]; linear_combination hw⟩
  have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(D : ℤ), -(b' : ℤ); -((a' : ℤ) * N), w] := rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem]; simp [hγ]
  · have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    have hw' : (D : ℝ) * w = a' * b' * N + 1 := by exact_mod_cast hw
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.GeneralLinearGroup.upperRightHom, mapGL_coe_matrix, hγ, Matrix.vecMul, dotProduct,
        Matrix.map_apply] <;> field_simp
    all_goals (try linear_combination hw')
    ring

variable {N D : ℕ} [NeZero N] [NeZero D] {k : ℤ}

theorem slash_upperRight_slash_fricke {φ : ℍ → ℂ}
    (hΓ : ∀ γ ∈ Gamma0 N, φ ∣[k] mapGL ℝ γ = φ) {η : ℂ}
    (hW : TauCeti.atkinLehnerNormalizer N k • (φ ∣[k] TauCeti.frickeGL ℝ N) = η • φ)
    (a' b' : ℕ) (w : ℤ) (hw : (D : ℤ) * w = a' * b' * N + 1) :
    (φ ∣[k] upperRightHom ((a' : ℝ) / D)) ∣[k] TauCeti.frickeGL ℝ (N * D * D) =
      ((TauCeti.atkinLehnerNormalizer N k)⁻¹ * η * (D : ℂ) ^ (k - 2)) •
        (φ ∣[k] upperRightHom ((b' : ℝ) / D)) := by
  obtain ⟨γ, hγ, hmat⟩ := upperRight_mul_frickeGL (N := N) (D := D) a' b' w hw
  have hc : TauCeti.atkinLehnerNormalizer N k ≠ 0 := by
    rw [TauCeti.atkinLehnerNormalizer_def]
    exact zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos N)))
  have hW' : φ ∣[k] TauCeti.frickeGL ℝ N =
      ((TauCeti.atkinLehnerNormalizer N k)⁻¹ * η) • φ := by
    rw [mul_smul, ← hW, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdγ : 0 < ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
    exact one_pos
  have hdS : 0 < ((Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (D : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne D))) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.det_fin_two, Matrix.natCast_apply]
      using NeZero.ne D
  rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashAction.slash_mul, hW', ModularForm.smul_slash_of_det_pos k hdγ, hΓ γ hγ,
    ModularForm.smul_slash_of_det_pos k hdS, ModularForm.slash_scalar,
    ModularForm.smul_slash_of_det_pos k (by simp), ModularForm.smul_slash_of_det_pos k (by simp),
    smul_smul]
  simp [mul_assoc]

/-- A sum over `ZMod D` of terms vanishing off the units is the sum over the units. -/
theorem sum_zmod_eq_sum_units {E : Type*} [AddCommMonoid E] (f : ZMod D → E)
    (hf : ∀ a, ¬ IsUnit a → f a = 0) : ∑ a, f a = ∑ u : (ZMod D)ˣ, f u := by
  classical
  have := Finset.sum_map Finset.univ ⟨((↑) : (ZMod D)ˣ → ZMod D), Units.val_injective⟩ f
  simp only [Function.Embedding.coeFn_mk] at this
  rw [← this]
  refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hf a ?_).symm
  rintro ⟨u, rfl⟩
  exact ha (Finset.mem_map_of_mem _ (Finset.mem_univ u))

omit [NeZero N] [NeZero D] in
/-- For a real character, `ψ(u)² = 1` on units. -/
theorem sq_of_inv_eq {ψ : DirichletCharacter ℂ D} (hψr : ψ⁻¹ = ψ) (u : (ZMod D)ˣ) :
    ψ u * ψ u = 1 := by
  have h := congrArg (fun χ : DirichletCharacter ℂ D => χ u) hψr
  simp only [MulChar.inv_apply_eq_inv'] at h
  have h0 : ψ u ≠ 0 := by
    have : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    exact left_ne_zero_of_mul_eq_one this
  calc ψ u * ψ u = (ψ u)⁻¹ * ψ u := by rw [h]
    _ = 1 := inv_mul_cancel₀ h0

theorem sqrt_mul_mul (N D : ℕ) : Real.sqrt ((N * D * D : ℕ) : ℝ) = Real.sqrt N * D := by
  push_cast
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]

/-- The twist sum `D⁻¹ ∑ₐ 𝓕ψ(a) φ(τ + a/D)`, as a combination of slashes by translations. -/
noncomputable def twistSum (k : ℤ) (ψ : DirichletCharacter ℂ D) (φ : ℍ → ℂ) : ℍ → ℂ :=
  (D : ℂ)⁻¹ • ∑ a : ZMod D, ZMod.dft (⇑ψ) a • (φ ∣[k] upperRightHom ((a.val : ℝ) / D))

omit [NeZero N] [NeZero D] in
theorem involutive_sigma (nU : (ZMod D)ˣ) :
    Function.Involutive (fun u : (ZMod D)ˣ => -(u * nU)⁻¹) := by
  intro u
  simp only [neg_mul, inv_neg, neg_neg]
  rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel, mul_one]

omit [NeZero N] in
theorem dft_sigma (hND : N.Coprime D) {ψ : DirichletCharacter ℂ D} (hψp : ψ.IsPrimitive)
    (hψr : ψ⁻¹ = ψ) (u : (ZMod D)ˣ) :
    ZMod.dft (⇑ψ) (u : ZMod D) =
      ψ (-(N : ZMod D)) * ZMod.dft (⇑ψ) ((-(u * ZMod.unitOfCoprime N hND)⁻¹ : (ZMod D)ˣ) :
        ZMod D) := by
  set nU := ZMod.unitOfCoprime N hND
  have hN : ((nU : (ZMod D)ˣ) : ZMod D) = N := ZMod.coe_unitOfCoprime N hND
  rw [hψp.fourierTransform_eq_inv_mul_gaussSum, hψp.fourierTransform_eq_inv_mul_gaussSum, hψr]
  have hinv : ψ (((u * nU)⁻¹ : (ZMod D)ˣ) : ZMod D) = ψ ((u * nU : (ZMod D)ˣ) : ZMod D) := by
    have h1 : ψ ((u * nU : (ZMod D)ˣ) : ZMod D) * ψ (((u * nU)⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h2 := sq_of_inv_eq hψr (u * nU)
    calc ψ (((u * nU)⁻¹ : (ZMod D)ˣ) : ZMod D)
        = (ψ ((u * nU : (ZMod D)ˣ) : ZMod D) * ψ ((u * nU : (ZMod D)ˣ) : ZMod D)) *
            ψ (((u * nU)⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [h2, one_mul]
      _ = ψ ((u * nU : (ZMod D)ˣ) : ZMod D) := by rw [mul_assoc, h1, mul_one]
  have hNN := sq_of_inv_eq hψr nU
  rw [Units.val_neg, neg_neg, hinv, Units.val_mul, map_mul, hN] at *
  rw [show (-(u : ZMod D)) = (-1) * u by ring, show (-(N : ZMod D)) = (-1) * N by ring,
    map_mul, map_mul]
  rw [hN] at hNN
  linear_combination (-(ψ (-1) * ψ u * gaussSum ψ ZMod.stdAddChar)) * hNN

theorem atkinLehnerNormalizer_mul_mul (N D : ℕ) [NeZero D] (k : ℤ) :
    TauCeti.atkinLehnerNormalizer (N * D * D) k =
      TauCeti.atkinLehnerNormalizer N k * (D : ℂ) ^ (2 - k) := by
  rw [TauCeti.atkinLehnerNormalizer_def, TauCeti.atkinLehnerNormalizer_def, sqrt_mul_mul,
    Complex.ofReal_mul, mul_zpow, Complex.ofReal_natCast]

/-- **The Fricke involution on a twist by a primitive real character** of modulus `D` prime to
the level `N`: if `φ` is `Γ₀(N)`-invariant with `𝒲_N φ = η φ`, then
`𝒲_{N D²}(φ ⊗ ψ) = η ψ(-N) (φ ⊗ ψ)`. -/
theorem fricke_twistSum (hND : N.Coprime D) {ψ : DirichletCharacter ℂ D} (hψp : ψ.IsPrimitive)
    (hψr : ψ⁻¹ = ψ) {φ : ℍ → ℂ} (hΓ : ∀ γ ∈ Gamma0 N, φ ∣[k] mapGL ℝ γ = φ) {η : ℂ}
    (hW : TauCeti.atkinLehnerNormalizer N k • (φ ∣[k] TauCeti.frickeGL ℝ N) = η • φ) :
    TauCeti.atkinLehnerNormalizer (N * D * D) k •
        (twistSum k ψ φ ∣[k] TauCeti.frickeGL ℝ (N * D * D)) =
      (η * ψ (-(N : ZMod D))) • twistSum k ψ φ := by
  set nU := ZMod.unitOfCoprime N hND
  set σ : (ZMod D)ˣ → (ZMod D)ˣ := fun u => -(u * nU)⁻¹ with hσdef
  set X : ZMod D → ℍ → ℂ := fun a => φ ∣[k] upperRightHom ((a.val : ℝ) / D) with hXdef
  set C : ℂ := (TauCeti.atkinLehnerNormalizer N k)⁻¹ * η * (D : ℂ) ^ (k - 2)
  have hdet : 0 < ((TauCeti.frickeGL ℝ (N * D * D) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := TauCeti.val_det_frickeGL_pos
  -- the slash of each unit translate
  have hX (u : (ZMod D)ˣ) : X u ∣[k] TauCeti.frickeGL ℝ (N * D * D) = C • X (σ u) := by
    have hdvd : D ∣ (u : ZMod D).val * ((σ u : (ZMod D)ˣ) : ZMod D).val * N + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      have hN : ((nU : (ZMod D)ˣ) : ZMod D) = N := ZMod.coe_unitOfCoprime N hND
      rw [← hN, hσdef]
      simp only [Units.val_neg, mul_neg, neg_mul]
      rw [← Units.val_mul, ← Units.val_mul,
        show u * (u * nU)⁻¹ * nU = 1 by rw [mul_comm u, mul_assoc, inv_mul_cancel],
        Units.val_one]
      ring
    obtain ⟨w, hw⟩ := hdvd
    exact slash_upperRight_slash_fricke hΓ hW _ _ (w : ℤ) (by exact_mod_cast hw.symm)
  have hnu (a : ZMod D) (ha : ¬ IsUnit a) : ZMod.dft (⇑ψ) a = 0 := by
    rw [hψp.fourierTransform_eq_inv_mul_gaussSum, MulChar.map_nonunit _ (by
      rwa [IsUnit.neg_iff]), zero_mul]
  have hC : TauCeti.atkinLehnerNormalizer (N * D * D) k * C = η := by
    have hc : TauCeti.atkinLehnerNormalizer N k ≠ 0 := by
      rw [TauCeti.atkinLehnerNormalizer_def]
      exact zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos N)))
    have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    rw [atkinLehnerNormalizer_mul_mul]
    simp only [C]
    rw [show TauCeti.atkinLehnerNormalizer N k * (D : ℂ) ^ (2 - k) *
        ((TauCeti.atkinLehnerNormalizer N k)⁻¹ * η * (D : ℂ) ^ (k - 2)) =
        (TauCeti.atkinLehnerNormalizer N k * (TauCeti.atkinLehnerNormalizer N k)⁻¹) *
          ((D : ℂ) ^ (2 - k) * (D : ℂ) ^ (k - 2)) * η by ring,
      mul_inv_cancel₀ hc, ← zpow_add₀ hD]
    simp
  -- the sum, over the units, reindexed by `σ`
  have hsum : (∑ a : ZMod D, ZMod.dft (⇑ψ) a • X a) ∣[k] TauCeti.frickeGL ℝ (N * D * D) =
      (C * ψ (-(N : ZMod D))) • ∑ a : ZMod D, ZMod.dft (⇑ψ) a • X a := by
    rw [SlashAction.sum_slash]
    simp_rw [ModularForm.smul_slash_of_det_pos k hdet]
    rw [sum_zmod_eq_sum_units _ (fun a ha => by rw [hnu a ha, zero_smul]),
      sum_zmod_eq_sum_units _ (fun a ha => by rw [hnu a ha, zero_smul]), Finset.smul_sum]
    simp_rw [hX]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm σ (involutive_sigma nU))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    have hσσ : σ (σ u) = u := involutive_sigma nU u
    have hNN : ψ (-(N : ZMod D)) * ψ (-(N : ZMod D)) = 1 := by
      have := sq_of_inv_eq hψr (-nU)
      rwa [Units.val_neg, ZMod.coe_unitOfCoprime] at this
    rw [hσσ, smul_smul, smul_smul, dft_sigma hND hψp hψr u]
    congr 1
    linear_combination (-(C * ZMod.dft (⇑ψ) ((σ u : (ZMod D)ˣ) : ZMod D))) * hNN
  simp only [twistSum]
  rw [ModularForm.smul_slash_of_det_pos k hdet, hsum, smul_smul, smul_smul, smul_smul]
  congr 1
  linear_combination ((D : ℂ)⁻¹ * ψ (-(N : ZMod D))) * hC


end AnalyticRankExpDecay

end
