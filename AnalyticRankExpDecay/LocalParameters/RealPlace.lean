module

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The discrete-series parameter at the real place

For `m ≥ 1` we construct the representation `Ind_{ℂ^×}^{W_ℝ} χ_m` of
`W_ℝ = ℂ^× ⊔ ℂ^× j ⊆ ℍ^×`, `χ_m(z) = (z/|z|)^m`: writing a quaternion as `u = z + w j`
(`z = re + imI·i`, `w = imJ + imK·i`) and `ζ = z/‖u‖`, `ω = w/‖u‖`,

`ρ(u) = [[ζ^m, (-1)^m ω^m], [ω̄^m, ζ̄^m]]`.

On `W_ℝ` one of `ζ, ω` vanishes, and `ρ` is multiplicative, continuous and unitary (hence
semisimple: the orthogonal complement of an invariant subspace is invariant). On `ℂ^×` it is
`diag(χ_m(z), χ_m(z)⁻¹)`, so it is a parameter of every form of weight `m + 1`. For weight `1`
(`m = 0`) the trivial parameter is used.

## Main results

* `exists_invariant_compl_of_unitary`: a representation by unitary matrices is semisimple.
* `discreteSeriesParameter`: the parameter `Ind_{ℂ^×}^{W_ℝ} (z/|z|)^m`, `m ≥ 1`.
* `realParameter`: the parameter used for weight `m + 1`.
* `isFormParameter_realParameter`: `realParameter (k - 1)` is a parameter of every form of
  weight `k` at the real place.
-/

@[expose] public section

open scoped Quaternion

open Matrix ComplexConjugate

namespace AnalyticRankExpDecay.LocalParameters

/-! ### A unitary representation is semisimple -/

/-- A representation by unitary matrices is semisimple: the orthogonal complement (for the
standard Hermitian product) of an invariant subspace is an invariant complement. -/
theorem exists_invariant_compl_of_unitary {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (hρ : ∀ g, (ρ g : Matrix (Fin d) (Fin d) ℂ)ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ) = 1)
    (V : Submodule ℂ (Fin d → ℂ))
    (hV : ∀ g, ∀ v ∈ V, ((ρ g : Matrix.GeneralLinearGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ).mulVec v ∈ V) :
    ∃ V' : Submodule ℂ (Fin d → ℂ), IsCompl V V' ∧
      ∀ g, ∀ v ∈ V', ((ρ g : Matrix.GeneralLinearGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ).mulVec v ∈ V' := by
  let e : (Fin d → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) := (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  set W := V.map (e : (Fin d → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
  refine ⟨Wᗮ.comap (e : (Fin d → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)), ?_, ?_⟩
  · have h := W.isCompl_orthogonal
    have h2 := (Submodule.orderIsoMapComap e).symm.isCompl h
    simp only [Submodule.orderIsoMapComap_symm_apply] at h2
    rwa [Submodule.comap_map_eq_of_injective e.injective] at h2
  · have hstar : ∀ g, (ρ g : Matrix (Fin d) (Fin d) ℂ)ᴴ = ((ρ g⁻¹ :
        Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := fun g => by
      calc (ρ g : Matrix (Fin d) (Fin d) ℂ)ᴴ
          = (ρ g : Matrix (Fin d) (Fin d) ℂ)ᴴ * ((ρ g : Matrix (Fin d) (Fin d) ℂ) *
              ((ρ g⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) := by
            rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hρ, Matrix.one_mul]
    have hinner : ∀ x y : Fin d → ℂ, inner ℂ (e x) (e y) = y ⬝ᵥ star x := fun _ _ => rfl
    intro g v hv
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_orthogonal] at hv ⊢
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have h1 := hv _ (Submodule.mem_map_of_mem (hV g⁻¹ x hx))
    simp only [LinearEquiv.coe_coe] at h1 ⊢
    rw [hinner] at h1 ⊢
    rw [← hstar, Matrix.star_mulVec, conjTranspose_conjTranspose] at h1
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    exact h1

/-! ### Quaternion coordinates -/

/-- `z(q) = re + imI·i`. -/
def zPart (q : ℍ[ℝ]) : ℂ := ⟨q.re, q.imI⟩

/-- `w(q) = imJ + imK·i` (so `q = z(q) + w(q) j`). -/
def wPart (q : ℍ[ℝ]) : ℂ := ⟨q.imJ, q.imK⟩

lemma zPart_mul (q r : ℍ[ℝ]) : zPart (q * r) = zPart q * zPart r - wPart q * conj (wPart r) := by
  apply Complex.ext <;> simp [zPart, wPart] <;> ring

lemma wPart_mul (q r : ℍ[ℝ]) : wPart (q * r) = zPart q * wPart r + wPart q * conj (zPart r) := by
  apply Complex.ext <;> simp [zPart, wPart] <;> ring

lemma zPart_one : zPart 1 = 1 := by apply Complex.ext <;> simp [zPart]

lemma wPart_one : wPart 1 = 0 := by apply Complex.ext <;> simp [wPart]

lemma normSq_zPart_add_normSq_wPart (q : ℍ[ℝ]) :
    Complex.normSq (zPart q) + Complex.normSq (wPart q) = ‖q‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [zPart, wPart, Complex.normSq_apply]
  ring

lemma zPart_mul_wPart_of_mem {u : ℍ[ℝ]ˣ} (hu : u ∈ realWeilGroup) :
    zPart (u : ℍ[ℝ]) * wPart (u : ℍ[ℝ]) = 0 := by
  rcases hu with h | h
  · have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) h
    simp [quaternionI] at h1 h2
    have : wPart (u : ℍ[ℝ]) = 0 := by apply Complex.ext <;> simp [wPart] <;> linarith
    rw [this, mul_zero]
  · have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imI) h
    simp [quaternionI] at h1 h2
    have : zPart (u : ℍ[ℝ]) = 0 := by apply Complex.ext <;> simp [zPart] <;> linarith
    rw [this, zero_mul]

/-! ### The normalized coordinates on `W_ℝ` -/

/-- The quaternion underlying `u ∈ W_ℝ`. -/
abbrev toQuaternion (u : realWeilGroup) : ℍ[ℝ] := ((u : ℍ[ℝ]ˣ) : ℍ[ℝ])

lemma norm_toQuaternion_ne_zero (u : realWeilGroup) : ‖toQuaternion u‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (Units.ne_zero _)

/-- `ζ(u) = z(u)/‖u‖`. -/
noncomputable def zeta (u : realWeilGroup) : ℂ := zPart (toQuaternion u) / (‖toQuaternion u‖ : ℂ)

/-- `ω(u) = w(u)/‖u‖`. -/
noncomputable def omega (u : realWeilGroup) : ℂ := wPart (toQuaternion u) / (‖toQuaternion u‖ : ℂ)

lemma zeta_mul (u v : realWeilGroup) :
    zeta (u * v) = zeta u * zeta v - omega u * conj (omega v) := by
  have hu := norm_toQuaternion_ne_zero u
  have hv := norm_toQuaternion_ne_zero v
  simp only [zeta, omega, toQuaternion, Subgroup.coe_mul, Units.val_mul, norm_mul, zPart_mul,
      map_div₀,
    Complex.conj_ofReal]
  push_cast
  field_simp

lemma omega_mul (u v : realWeilGroup) :
    omega (u * v) = zeta u * omega v + omega u * conj (zeta v) := by
  have hu := norm_toQuaternion_ne_zero u
  have hv := norm_toQuaternion_ne_zero v
  simp only [zeta, omega, toQuaternion, Subgroup.coe_mul, Units.val_mul, norm_mul, wPart_mul,
      map_div₀,
    Complex.conj_ofReal]
  push_cast
  field_simp

lemma zeta_one : zeta 1 = 1 := by simp [zeta, toQuaternion, zPart_one]

lemma omega_one : omega 1 = 0 := by simp [omega, toQuaternion, wPart_one]

lemma zeta_mul_omega (u : realWeilGroup) : zeta u * omega u = 0 := by
  rw [zeta, omega, div_mul_div_comm, zPart_mul_wPart_of_mem u.2, zero_div]

lemma normSq_zeta_add_normSq_omega (u : realWeilGroup) :
    Complex.normSq (zeta u) + Complex.normSq (omega u) = 1 := by
  have hu := norm_toQuaternion_ne_zero u
  rw [zeta, omega, Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, ← add_div,
    normSq_zPart_add_normSq_wPart, sq, div_self (mul_ne_zero hu hu)]

/-! ### The representation -/

/-- `ρ_m(u) = [[ζ^m, (-1)^m ω^m], [ω̄^m, ζ̄^m]]`. -/
noncomputable def realMat (m : ℕ) (u : realWeilGroup) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![zeta u ^ m, (-1) ^ m * omega u ^ m; conj (omega u) ^ m, conj (zeta u) ^ m]

lemma realMat_entries {m : ℕ} (hm0 : m ≠ 0) {a b c e : ℂ} (hab : a * b = 0) (hce : c * e = 0) :
    (a * c - b * conj e) ^ m = a ^ m * c ^ m + (-1) ^ m * b ^ m * conj e ^ m ∧
    (-1) ^ m * (a * e + b * conj c) ^ m =
      a ^ m * ((-1) ^ m * e ^ m) + (-1) ^ m * b ^ m * conj c ^ m ∧
    conj (a * e + b * conj c) ^ m = conj b ^ m * c ^ m + conj a ^ m * conj e ^ m ∧
    conj (a * c - b * conj e) ^ m = conj b ^ m * ((-1) ^ m * e ^ m) + conj a ^ m * conj c ^ m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rcases mul_eq_zero.mp hab with rfl | rfl <;> rcases mul_eq_zero.mp hce with rfl | rfl <;>
    simp only [map_mul, map_zero, map_neg, Complex.conj_conj, zero_mul, mul_zero,
      zero_add, add_zero, sub_zero, zero_sub, zero_pow hm0] <;>
    ring

lemma realMat_mul {m : ℕ} (hm : 1 ≤ m) (u v : realWeilGroup) :
    realMat m (u * v) = realMat m u * realMat m v := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨e1, e2, e3, e4⟩ := realMat_entries hm0 (zeta_mul_omega u) (zeta_mul_omega v)
  rw [realMat, realMat, realMat, zeta_mul, omega_mul, Matrix.mul_fin_two, e1, mul_assoc, e2, e3, e4]

lemma realMat_one {m : ℕ} (hm : 1 ≤ m) : realMat m 1 = 1 := by
  have hm0 : m ≠ 0 := by omega
  rw [realMat, zeta_one, omega_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [zero_pow hm0]

/-- `ρ_m` as a monoid homomorphism to the matrices. -/
noncomputable def realMatHom (m : ℕ) (hm : 1 ≤ m) :
    realWeilGroup →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := realMat m
  map_one' := realMat_one hm
  map_mul' := realMat_mul hm

lemma realMat_unitary {m : ℕ} (hm : 1 ≤ m) (u : realWeilGroup) :
    (realMat m u)ᴴ * realMat m u = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hn := normSq_zeta_add_normSq_omega u
  have hc : ∀ z : ℂ, Complex.normSq z = 1 → conj z * z = 1 ∧ z * conj z = 1 := fun z hz => by
    have := Complex.normSq_eq_conj_mul_self (z := z)
    rw [hz] at this
    exact ⟨by rw [← this]; norm_num, by rw [mul_comm, ← this]; norm_num⟩
  have hneg : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [realMat]
  rcases mul_eq_zero.mp (zeta_mul_omega u) with h1 | h1
  · rw [h1, map_zero, zero_add] at hn
    obtain ⟨hc1, hc2⟩ := hc _ hn
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zero_pow hm0, ← mul_pow, hc1, hc2,
        conjTranspose_apply]
  · rw [h1, map_zero, add_zero] at hn
    obtain ⟨hc1, hc2⟩ := hc _ hn
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zero_pow hm0, ← mul_pow, hc1, hc2,
        conjTranspose_apply]

/-! ### Continuity -/

lemma continuous_toQuaternion : Continuous toQuaternion :=
    Units.continuous_val.comp continuous_subtype_val

lemma zPart_eq (q : ℍ[ℝ]) : zPart q = (q.re : ℂ) + (q.imI : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [zPart]

lemma wPart_eq (q : ℍ[ℝ]) : wPart q = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [wPart]

lemma continuous_zPart : Continuous zPart := by
  rw [show zPart = fun q : ℍ[ℝ] => (q.re : ℂ) + (q.imI : ℂ) * Complex.I from funext zPart_eq]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imI).mul continuous_const)

lemma continuous_wPart : Continuous wPart := by
  rw [show wPart = fun q : ℍ[ℝ] => (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I from funext wPart_eq]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_imJ).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imK).mul continuous_const)

lemma continuous_norm_toQuaternion : Continuous fun u : realWeilGroup =>
    ((‖toQuaternion u‖ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_norm.comp continuous_toQuaternion)

lemma continuous_zeta : Continuous zeta :=
  (continuous_zPart.comp continuous_toQuaternion).div continuous_norm_toQuaternion
    (fun u => by exact_mod_cast norm_toQuaternion_ne_zero u)

lemma continuous_omega : Continuous omega :=
  (continuous_wPart.comp continuous_toQuaternion).div continuous_norm_toQuaternion
    (fun u => by exact_mod_cast norm_toQuaternion_ne_zero u)

lemma continuous_realMat (m : ℕ) : Continuous (realMat m) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_zeta.pow m
  · exact continuous_const.mul (continuous_omega.pow m)
  · exact (Complex.continuous_conj.comp continuous_omega).pow m
  · exact (Complex.continuous_conj.comp continuous_zeta).pow m

/-! ### The parameter -/

lemma realMatHom_toHomUnits_val (m : ℕ) (hm : 1 ≤ m) (u : realWeilGroup) :
    (((realMatHom m hm).toHomUnits u : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = realMat m u := rfl

/-- The discrete-series parameter `Ind_{ℂ^×}^{W_ℝ} (z/|z|)^m`, for `m ≥ 1`. -/
noncomputable def discreteSeriesParameter (m : ℕ) (hm : 1 ≤ m) : RealLocalParameter 2 where
  rho := (realMatHom m hm).toHomUnits
  continuous_rho := by
    refine Units.continuous_iff.mpr ⟨continuous_realMat m, ?_⟩
    have : (fun u : realWeilGroup => (((realMatHom m hm).toHomUnits u)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) ℂ).val) = fun u => realMat m u⁻¹ := by
      funext u; rw [← map_inv]; rfl
    rw [this]
    exact (continuous_realMat m).comp continuous_inv
  semisimple V hV :=
    exists_invariant_compl_of_unitary (realMatHom m hm).toHomUnits
      (fun u => by rw [realMatHom_toHomUnits_val]; exact realMat_unitary hm u) V hV

/-- The trivial parameter at the real place. -/
noncomputable def trivialRealParameter : RealLocalParameter 2 := trivialLocalParameter .real 2

lemma trivialRealParameter_rho : trivialRealParameter.rho = 1 := rfl

/-- The parameter at the real place used for weight `m + 1`: the discrete-series parameter for
`m ≥ 1`, the trivial parameter for `m = 0`. -/
noncomputable def realParameter (m : ℕ) : RealLocalParameter 2 :=
  if hm : 1 ≤ m then discreteSeriesParameter m hm else trivialRealParameter

lemma realMat_of_wPart_eq_zero {m : ℕ} (hm : 1 ≤ m) (u : realWeilGroup)
    (hw : wPart (toQuaternion u) = 0) :
    realMat m u = Matrix.diagonal
        ![(zPart (toQuaternion u) / ((‖zPart (toQuaternion u)‖ : ℝ) : ℂ)) ^ m,
      ((zPart (toQuaternion u) / ((‖zPart (toQuaternion u)‖ : ℝ) : ℂ)) ^ m)⁻¹] := by
  have hm0 : m ≠ 0 := by omega
  have hω : omega u = 0 := by rw [omega, hw, zero_div]
  have hnorm : ‖toQuaternion u‖ = ‖zPart (toQuaternion u)‖ := by
    have h := normSq_zPart_add_normSq_wPart (toQuaternion u)
    rw [hw, map_zero, add_zero, Complex.normSq_eq_norm_sq] at h
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h).symm
  have hζ : zeta u = zPart (toQuaternion u) / ((‖zPart (toQuaternion u)‖ : ℝ) : ℂ) := by
    rw [zeta, hnorm]
  have hn : Complex.normSq (zeta u) = 1 := by
    have := normSq_zeta_add_normSq_omega u
    rwa [hω, map_zero, add_zero] at this
  have hinv : (zeta u)⁻¹ = conj (zeta u) := by
    rw [Complex.inv_def, hn]; simp
  rw [realMat, hω, ← hζ, ← inv_pow, hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [zero_pow hm0]

/-- **The real place**: `realParameter (k - 1)` is a parameter of every form of weight `k`. -/
theorem isFormParameter_realParameter (g : HolomorphicNewform) :
    IsFormParameter g .real (realParameter (weight g - 1)) := by
  refine ⟨1, fun u hJ hK => ?_⟩
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hw : wPart (toQuaternion u) = 0 := by apply Complex.ext <;> simp [wPart, hJ, hK]
  by_cases hm : 1 ≤ weight g - 1
  · rw [realParameter, dite_eq_left hm]
    exact realMat_of_wPart_eq_zero hm u hw
  · have h0 : weight g - 1 = 0 := by omega
    rw [realParameter, dite_eq_right hm, trivialRealParameter_rho, h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp


end AnalyticRankExpDecay.LocalParameters

end
