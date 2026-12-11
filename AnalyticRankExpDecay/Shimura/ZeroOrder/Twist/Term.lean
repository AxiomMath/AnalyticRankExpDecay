module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistSpan

import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.ALTwist
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCuspHecke.Basic
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Periodic
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistMCusp

/-!
# The coefficients of `twistG χ ∣ W⁻¹` at the `M`-cusps

Let `W = alGL S a`, `χ` a character modulo `p^j` with `j < a`, and `σ` an `M`-lift of `Z`
(`σ ≡ 1 mod p^L`). The function `(twistG S χ ∣ W⁻¹) ∣ σ` has a width-`q` expansion whose
coefficient at `p^e n'` (`p ∤ n'`) is `E(e) · ω(n') · newformCuspCoeff S (conjD (w e) Z) n'`, with
`E` independent of `Z` and `n'`, `|ω| = 1`, and `w e` independent of `χ`.

With `G = twistNewform S χ` of level `p^c M`: `twistG S χ = ∑_t e_t V_{p^t} G` (`twistG_eq_sum`),
and `diag(p^t, 1) W⁻¹ σ` factors (`scaleP_mul_alGL_inv_mul_eq`) as a scalar times
`A' · ρ · diag(p^L, 1) · diag(p^{L+c+t-a}, 1)⁻¹` with `ρ` an `M`-lift of `conjD (p^{c+t-a}) Z` and
`A'` (`alTermMatrix`) an Atkin–Lehner matrix of level `p^c M` congruent to `alMat S c` modulo
`p^{2c}`. Congruent Atkin–Lehner matrices act alike on `G` (`slash_atkinLehnerGL_eq_of_modEq`), so
`G ∣ A' = μ twistNewform S χ⁻¹` (`slash_al_twistNewform`); the width-`M` data of
`twistNewform S χ⁻¹ ∣ ρ` (`hasQExp_cuspCoeff`), spread and widened, together with
`cuspCoeff_prime_pow_mul` and `cuspCoeff_twistNewform`, give the coefficients.

## Main definitions

* `MData`: the congruences satisfied by the entries of `sLift⁻¹ σ`.
* `termMatrix`, `alTermMatrix`: the integral matrices of the factorization.

## Main results

* `isAtkinLehnerMatrix_alTermMatrix`, `alTermMatrix_modEq`: `alTermMatrix` is an Atkin–Lehner matrix
  congruent to `alMat S c`.
* `scaleP_mul_alGL_inv_mul_eq`: the factorization of `diag(p^t, 1) W⁻¹ σ`.
* `term_formula`: the coefficient formula above.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-! ### Slashing by `diag(d, 1)^{±1}` on expansions -/

theorem slash_scaleGL_inv_apply (d : ℕ) [NeZero d] (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] (TauCeti.scaleGL d)⁻¹) τ = (d : ℂ) ^ (1 - k) * f ((TauCeti.scaleGL d)⁻¹ • τ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h := TauCeti.slash_scaleGL_apply (d := d) k (f ∣[k] (TauCeti.scaleGL d)⁻¹)
    ((TauCeti.scaleGL d)⁻¹ • τ)
  rw [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one, smul_inv_smul] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hd]
  simp

theorem HasQExp.slash_scaleGL {φ : ℍ → ℂ} {W : ℝ} {c : ℕ → ℂ} (h : HasQExp φ W c) (d : ℕ)
    [NeZero d] (k : ℤ) :
    HasQExp (φ ∣[k] TauCeti.scaleGL d) W (fun n => (d : ℂ) ^ (k - 1) * spread d c n) := by
  refine (h.comp_scale d).const_mul _ |>.congr_fun (fun τ => ?_)
  rw [TauCeti.slash_scaleGL_apply]

theorem HasQExp.slash_scaleGL_inv {φ : ℍ → ℂ} {W : ℝ} {c : ℕ → ℂ} (h : HasQExp φ W c) (d : ℕ)
    [NeZero d] (k : ℤ) :
    HasQExp (φ ∣[k] (TauCeti.scaleGL d)⁻¹) (d * W) (fun n => (d : ℂ) ^ (1 - k) * c n) := by
  refine (h.comp_scale_inv d).const_mul _ |>.congr_fun (fun τ => ?_)
  rw [slash_scaleGL_inv_apply]

/-! ### Atkin–Lehner matrices congruent modulo `p^{2c}` -/

/-- Atkin–Lehner matrices congruent modulo `p^{2c}` act alike on a newform with `NebP S F c`. -/
theorem slash_atkinLehnerGL_eq_of_modEq {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hF : NebP S F c) {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : TauCeti.IsAtkinLehnerMatrix N (S.p ^ c) A)
    (hB : TauCeti.IsAtkinLehnerMatrix N (S.p ^ c) B)
    (hAB : ∀ i j, (S.p : ℤ) ^ (2 * c) ∣ A i j - B i j) :
    ⇑F.toCuspForm ∣[k] TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA =
      ⇑F.toCuspForm ∣[k] TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hB := by
  have hQ0 : S.p ^ c ≠ 0 := pow_ne_zero _ S.hp.ne_zero
  have hQN : S.p ^ c ∣ N := hN ▸ dvd_mul_right _ _
  obtain ⟨γ, hγ, hAγ⟩ := hB.exists_mem_Gamma0_eq_mul_left hQ0 hQN hA
  -- `γ₁₁ ≡ 1 (mod p^c)`
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = (S.p : ℤ) ^ c := by
    have := hB.det_eq
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hA10 : A 1 0 = γ 1 0 * B 0 0 + γ 1 1 * B 1 0 := by
    rw [hAγ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA11 : A 1 1 = γ 1 0 * B 0 1 + γ 1 1 * B 1 1 := by
    rw [hAγ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hkey : (S.p : ℤ) ^ c * (γ 1 1 - 1) = B 0 0 * (A 1 1 - B 1 1) - B 0 1 * (A 1 0 - B 1 0) := by
    rw [hA10, hA11, ← hdetB]; ring
  have hγ11 : (S.p : ℤ) ^ c ∣ γ 1 1 - 1 := by
    have h2 : (S.p : ℤ) ^ c * (S.p : ℤ) ^ c ∣ (S.p : ℤ) ^ c * (γ 1 1 - 1) := by
      rw [hkey, ← pow_add, ← two_mul]
      exact dvd_sub (dvd_mul_of_dvd_right (hAB 1 1) _) (dvd_mul_of_dvd_right (hAB 1 0) _)
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast S.hp.ne_zero))).mp h2
  -- the slash
  have hGL : TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA =
      Matrix.SpecialLinearGroup.mapGL ℝ γ * TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hB := by
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_atkinLehnerGL, TauCeti.coe_atkinLehnerGL,
      hAγ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hneb := (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k F.χ F.toCuspForm).mp
    F.mem_charSpace ⟨γ, hγ⟩
  have hχ : F.χ ((CongruenceSubgroup.Gamma0Map N).toHomUnits ⟨γ, hγ⟩) = 1 := by
    apply hF
    rw [MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply, ZMod.natCast_val,
      ZMod.cast_intCast hQN]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (S.p ^ c)).mpr (by exact_mod_cast hγ11)
    push_cast at this
    linear_combination this
  rw [hGL, SlashAction.slash_mul, hneb, hχ, Units.val_one, one_smul]

/-! ### The factorization of `diag(p^t,1) W⁻¹ σ` -/

/-- The matrix data of `sLift⁻¹ σ` for an `M`-cusp lift `σ`. -/
structure MData (σ : SL(2, ℤ)) (Z : SL(2, ZMod S.M)) (m : SL(2, ℤ)) (m00' m11' : ℤ) : Prop where
  hm : m = (sLift S)⁻¹ * σ
  h00 : m 0 0 = (S.p : ℤ) ^ S.L * m00'
  h11 : m 1 1 = (S.p : ℤ) ^ S.L * m11'
  h01 : (S.p : ℤ) ^ S.L ∣ m 0 1 + sLift S 0 1
  h10 : (S.p : ℤ) ^ S.L ∣ m 1 0 + sLift S 1 0
  hM : redZ S.M m = Z

/-- The matrix data of `sLift⁻¹ σ` exist for every `M`-lift `σ`. -/
theorem exists_mData {σ : SL(2, ℤ)} {Z : SL(2, ZMod S.M)} (hσ : IsMLift S Z σ) :
    ∃ m m00' m11', MData S σ Z m m00' m11' := by
  obtain ⟨hσM, hσp⟩ := hσ
  have hs := redZ_sLift S
  have hsM := redZ_sLift_M S
  set P : ℤ := ((S.p ^ S.L : ℕ) : ℤ) with hP
  have hPe : P = (S.p : ℤ) ^ S.L := by rw [hP]; push_cast; rfl
  -- congruences of `σ` and `sLift` modulo `p^L`
  have dσ : ∀ i j, P ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j =>
    dvd_sub_of_redZ_eq hσp i j (by fin_cases i <;> fin_cases j <;> simp)
  have ds : ∀ i j, P ∣ sLift S i j - !![(0 : ℤ), -1; 1, 0] i j := fun i j =>
    dvd_sub_of_redZ_eq hs i j (by fin_cases i <;> fin_cases j <;> simp [sMat])
  have σ01 : P ∣ σ 0 1 := by simpa using dσ 0 1
  have σ10 : P ∣ σ 1 0 := by simpa using dσ 1 0
  have σ00 : P ∣ σ 0 0 - 1 := by simpa using dσ 0 0
  have σ11 : P ∣ σ 1 1 - 1 := by simpa using dσ 1 1
  have s00 : P ∣ sLift S 0 0 := by simpa using ds 0 0
  have s11 : P ∣ sLift S 1 1 := by simpa using ds 1 1
  set m : SL(2, ℤ) := (sLift S)⁻¹ * σ with hm
  have hme : ∀ i j, m i j = (Matrix.adjugate (sLift S : Matrix (Fin 2) (Fin 2) ℤ) *
      (σ : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by
    rw [hm, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  have e00 : m 0 0 = sLift S 1 1 * σ 0 0 - sLift S 0 1 * σ 1 0 := by
    rw [hme]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e01 : m 0 1 = sLift S 1 1 * σ 0 1 - sLift S 0 1 * σ 1 1 := by
    rw [hme]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e10 : m 1 0 = -(sLift S 1 0 * σ 0 0) + sLift S 0 0 * σ 1 0 := by
    rw [hme]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : m 1 1 = -(sLift S 1 0 * σ 0 1) + sLift S 0 0 * σ 1 1 := by
    rw [hme]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have d00 : P ∣ m 0 0 := by
    rw [e00]; exact dvd_sub (dvd_mul_of_dvd_left s11 _) (dvd_mul_of_dvd_right σ10 _)
  have d11 : P ∣ m 1 1 := by
    rw [e11]; exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right σ01 _)) (dvd_mul_of_dvd_left s00 _)
  obtain ⟨m00', h00⟩ := d00
  obtain ⟨m11', h11⟩ := d11
  refine ⟨m, m00', m11', ⟨rfl, by rw [h00, hPe], by rw [h11, hPe], ?_, ?_, ?_⟩⟩
  · rw [← hPe, e01]
    have : sLift S 1 1 * σ 0 1 - sLift S 0 1 * σ 1 1 + sLift S 0 1 =
        sLift S 1 1 * σ 0 1 - sLift S 0 1 * (σ 1 1 - 1) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right σ01 _) (dvd_mul_of_dvd_right σ11 _)
  · rw [← hPe, e10]
    have : -(sLift S 1 0 * σ 0 0) + sLift S 0 0 * σ 1 0 + sLift S 1 0 =
        -(sLift S 1 0 * (σ 0 0 - 1)) + sLift S 0 0 * σ 1 0 := by ring
    rw [this]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right σ00 _)) (dvd_mul_of_dvd_right σ10 _)
  · rw [hm, map_mul, map_inv, hsM, hσM, inv_one, one_mul]

/-- `A_t = [[p^{L+c+t-a} m₀₀', m₀₁], [p^c m₁₀, p^{L+a-t} m₁₁']]`. -/
def termMatrix (c t : ℕ) (m : SL(2, ℤ)) (m00' m11' : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(S.p : ℤ) ^ (S.L + c + t - S.a) * m00', m 0 1;
     (S.p : ℤ) ^ c * m 1 0, (S.p : ℤ) ^ (S.L + S.a - t) * m11']

/-- `A' = -A_t ρ⁻¹`. -/
def alTermMatrix (c t : ℕ) (m : SL(2, ℤ)) (m00' m11' : ℤ) (ρ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2)
    ℤ :=
  -(termMatrix S c t m m00' m11' * ((ρ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))

theorem alTermMatrix_mul (c t : ℕ) (m : SL(2, ℤ)) (m00' m11' : ℤ) (ρ : SL(2, ℤ)) :
    alTermMatrix S c t m m00' m11' ρ * (ρ : Matrix (Fin 2) (Fin 2) ℤ) = -termMatrix S c t m m00'
        m11' := by
  rw [alTermMatrix, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem det_termMatrix {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)} {Z : SL(2, ZMod S.M)}
    {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') :
    (termMatrix S c t m m00' m11').det = (S.p : ℤ) ^ c := by
  have hL : S.L = 6 * S.a := rfl
  have hdet : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
    have := m.2; rwa [Matrix.det_fin_two] at this
  rw [hm.h00, hm.h11] at hdet
  rw [termMatrix, Matrix.det_fin_two_of]
  have he : (S.p : ℤ) ^ (S.L + c + t - S.a) * (S.p : ℤ) ^ (S.L + S.a - t) =
      (S.p : ℤ) ^ c * ((S.p : ℤ) ^ S.L * (S.p : ℤ) ^ S.L) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  linear_combination (S.p : ℤ) ^ c * hdet + m00' * m11' * he

theorem det_alTermMatrix {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)} {Z : SL(2, ZMod S.M)}
    {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') (ρ : SL(2, ℤ)) :
    (alTermMatrix S c t m m00' m11' ρ).det = (S.p : ℤ) ^ c := by
  rw [alTermMatrix, Matrix.det_neg, Matrix.det_mul, det_termMatrix S hct hm,
      Matrix.SpecialLinearGroup.det_coe]
  simp

/-- `alTermMatrix ≡ alMat S c (mod p^{2c})`. -/
theorem alTermMatrix_modEq {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)} {Z : SL(2, ZMod S.M)}
    {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') {ρ : SL(2, ℤ)}
    (hρ : redZ (S.p ^ S.L) ρ = 1) (i j : Fin 2) :
    (S.p : ℤ) ^ (2 * c) ∣ alTermMatrix S c t m m00' m11' ρ i j - alMat S c i j := by
  have hL : S.L = 6 * S.a := rfl
  set P : ℤ := (S.p : ℤ) ^ S.L with hP
  set Q : ℤ := (S.p : ℤ) ^ (2 * c) with hQ
  have hPn : ((S.p ^ S.L : ℕ) : ℤ) = P := by push_cast; rfl
  have QP : Q ∣ P := pow_dvd_pow _ (by omega)
  have Qu : Q ∣ (S.p : ℤ) ^ (S.L + c + t - S.a) := pow_dvd_pow _ (by omega)
  have Qv : Q ∣ (S.p : ℤ) ^ (S.L + S.a - t) := pow_dvd_pow _ (by omega)
  have QcP : Q ∣ (S.p : ℤ) ^ c * P := by
    rw [hP, ← pow_add]; exact pow_dvd_pow _ (by omega)
  have dρ : ∀ i j, P ∣ ρ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by
    rw [← hPn]; exact dvd_sub_of_redZ_eq hρ i j (by fin_cases i <;> fin_cases j <;> simp)
  have ds : ∀ i j, P ∣ sLift S i j - !![(0 : ℤ), -1; 1, 0] i j := fun i j => by
    rw [← hPn]
    exact dvd_sub_of_redZ_eq (redZ_sLift S) i j (by fin_cases i <;> fin_cases j <;> simp [sMat])
  have r01 : P ∣ ρ 0 1 := by simpa using dρ 0 1
  have r10 : P ∣ ρ 1 0 := by simpa using dρ 1 0
  have r00 : P ∣ ρ 0 0 - 1 := by simpa using dρ 0 0
  have r11 : P ∣ ρ 1 1 - 1 := by simpa using dρ 1 1
  have s00 : P ∣ sLift S 0 0 := by simpa using ds 0 0
  have s11 : P ∣ sLift S 1 1 := by simpa using ds 1 1
  have h01 := hm.h01
  have h10 := hm.h10
  have hAp : ∀ i j, alTermMatrix S c t m m00' m11' ρ i j = (-(termMatrix S c t m m00' m11' *
      Matrix.adjugate (ρ : Matrix (Fin 2) (Fin 2) ℤ))) i j := fun i j => by
    rw [alTermMatrix, Matrix.SpecialLinearGroup.coe_inv]
  have hal : ∀ i j, alMat S c i j = ((sLift S : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(S.p : ℤ) ^ c, 0; 0, 1]) i j := fun _ _ => rfl
  rw [hAp, hal]
  fin_cases i <;> fin_cases j <;>
    simp only [termMatrix, Matrix.adjugate_fin_two, Matrix.neg_apply, Matrix.mul_apply,
        Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, mul_zero, add_zero, zero_add, mul_one]
  · have e : -((S.p : ℤ) ^ (S.L + c + t - S.a) * m00' * ρ 1 1 + m 0 1 * -ρ 1 0) -
        sLift S 0 0 * (S.p : ℤ) ^ c =
        -((S.p : ℤ) ^ (S.L + c + t - S.a) * (m00' * ρ 1 1)) + m 0 1 * ρ 1 0 -
          sLift S 0 0 * (S.p : ℤ) ^ c := by ring
    rw [e]
    exact dvd_sub (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left Qu _))
      (dvd_mul_of_dvd_right (QP.trans r10) _)) (dvd_mul_of_dvd_left (QP.trans s00) _)
  · have e : -((S.p : ℤ) ^ (S.L + c + t - S.a) * m00' * -ρ 0 1 + m 0 1 * ρ 0 0) - sLift S 0 1 =
        (S.p : ℤ) ^ (S.L + c + t - S.a) * (m00' * ρ 0 1) - m 0 1 * (ρ 0 0 - 1) -
          (m 0 1 + sLift S 0 1) := by ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left Qu _) (dvd_mul_of_dvd_right (QP.trans r00) _))
      (QP.trans h01)
  · have e : -((S.p : ℤ) ^ c * m 1 0 * ρ 1 1 + (S.p : ℤ) ^ (S.L + S.a - t) * m11' * -ρ 1 0) -
        sLift S 1 0 * (S.p : ℤ) ^ c =
        -((S.p : ℤ) ^ c * (m 1 0 * (ρ 1 1 - 1) + (m 1 0 + sLift S 1 0))) +
          (S.p : ℤ) ^ (S.L + S.a - t) * (m11' * ρ 1 0) := by ring
    rw [e]
    refine dvd_add (dvd_neg.mpr ?_) (dvd_mul_of_dvd_left Qv _)
    exact QcP.trans (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right r11 _) h10))
  · have e : -((S.p : ℤ) ^ c * m 1 0 * -ρ 0 1 + (S.p : ℤ) ^ (S.L + S.a - t) * m11' * ρ 0 0) -
        sLift S 1 1 = (S.p : ℤ) ^ c * m 1 0 * ρ 0 1 -
          (S.p : ℤ) ^ (S.L + S.a - t) * (m11' * ρ 0 0) - sLift S 1 1 := by ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (QP.trans r01) _) (dvd_mul_of_dvd_left Qv _))
      (QP.trans s11)

theorem M_dvd_alTermMatrix {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)} {Z : SL(2, ZMod S.M)}
    {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') {ρ : SL(2, ℤ)}
    (hρ : redZ S.M ρ = Hecke.conjD ((primeUnit S) ^ ((c : ℤ) + t - S.a)) Z) :
    (S.M : ℤ) ∣ alTermMatrix S c t m m00' m11' ρ 1 0 := by
  have hL : S.L = 6 * S.a := rfl
  set U := primeUnit S
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hAp : alTermMatrix S c t m m00' m11' ρ 1 0 = -((S.p : ℤ) ^ c * m 1 0 * ρ 1 1 +
      (S.p : ℤ) ^ (S.L + S.a - t) * m11' * -ρ 1 0) := by
    rw [alTermMatrix, Matrix.SpecialLinearGroup.coe_inv]
    simp [termMatrix, Matrix.adjugate_fin_two]
  have e10 : ((m 1 0 : ℤ) : ZMod S.M) = Z 1 0 := by rw [← redZ_apply, hm.hM]
  have e11 : (((S.p : ℤ) ^ S.L * m11' : ℤ) : ZMod S.M) = Z 1 1 := by
    rw [← hm.h11, ← redZ_apply, hm.hM]
  have r11 : ((ρ 1 1 : ℤ) : ZMod S.M) = Z 1 1 := by
    rw [← redZ_apply, hρ, Hecke.conjD_apply]; simp
  have r10 : ((ρ 1 0 : ℤ) : ZMod S.M) =
      Z 1 0 * ((U ^ ((c : ℤ) + t - S.a) : (ZMod S.M)ˣ) : ZMod S.M) := by
    rw [← redZ_apply, hρ, Hecke.conjD_apply]; simp
  have key :
      ((U ^ (((S.L + S.a - t : ℕ) : ℤ)) * U ^ ((c : ℤ) + t - S.a) : (ZMod S.M)ˣ) : ZMod S.M) =
      (S.p : ZMod S.M) ^ c * (S.p : ZMod S.M) ^ S.L := by
    rw [← _root_.zpow_add,
      show ((S.L + S.a - t : ℕ) : ℤ) + ((c : ℤ) + t - S.a) = ((c + S.L : ℕ) : ℤ) by
        push_cast; omega, zpow_natCast, Units.val_pow_eq_pow_val, coe_primeUnit, pow_add]
  have key' :
      (S.p : ZMod S.M) ^ (S.L + S.a - t) * ((U ^ ((c : ℤ) + t - S.a) : (ZMod S.M)ˣ) : ZMod S.M) =
      (S.p : ZMod S.M) ^ c * (S.p : ZMod S.M) ^ S.L := by
    rw [← key, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_primeUnit]
  rw [hAp]
  push_cast
  push_cast at e11
  rw [e10, r11, r10]
  linear_combination (Z 1 0 * m11') * key' + (S.p : ZMod S.M) ^ c * Z 1 0 * e11

/-- `alTermMatrix` is an Atkin–Lehner matrix of level `p^c M` for `p^c`. -/
theorem isAtkinLehnerMatrix_alTermMatrix {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)}
    {Z : SL(2, ZMod S.M)} {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') {ρ : SL(2, ℤ)}
    (hρp : redZ (S.p ^ S.L) ρ = 1)
    (hρM : redZ S.M ρ = Hecke.conjD ((primeUnit S) ^ ((c : ℤ) + t - S.a)) Z) :
    TauCeti.IsAtkinLehnerMatrix (S.p ^ c * S.M) (S.p ^ c) (alTermMatrix S c t m m00' m11' ρ) := by
  have hL : S.L = 6 * S.a := rfl
  have hal := isAtkinLehnerMatrix_alMat S (c := c) (by omega)
  have hpc : ((S.p ^ c : ℕ) : ℤ) = (S.p : ℤ) ^ c := by push_cast; rfl
  have h2c : ((S.p ^ c : ℕ) : ℤ) ∣ (S.p : ℤ) ^ (2 * c) := by
    rw [hpc]; exact pow_dvd_pow _ (by omega)
  have of_al : ∀ i j, ((S.p ^ c : ℕ) : ℤ) ∣ alMat S c i j →
      ((S.p ^ c : ℕ) : ℤ) ∣ alTermMatrix S c t m m00' m11' ρ i j := fun i j h => by
    have := h2c.trans (alTermMatrix_modEq S hct hm hρp i j)
    simpa using dvd_add this h
  refine ⟨of_al 0 0 hal.dvd_apply_zero_zero, ?_, of_al 1 1 hal.dvd_apply_one_one,
    by rw [det_alTermMatrix S hct hm]; push_cast; rfl⟩
  have h1 : ((S.p ^ c : ℕ) : ℤ) ∣ alTermMatrix S c t m m00' m11' ρ 1 0 :=
    of_al 1 0 ((Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans hal.dvd_apply_one_zero)
  have h2 := M_dvd_alTermMatrix S hct hm hρM
  have hcop : IsCoprime ((S.p ^ c : ℕ) : ℤ) (S.M : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact S.coprime_pow_M c)
  push_cast
  exact_mod_cast hcop.mul_dvd h1 h2

/-- The scalar `-p^{t-a}`. -/
def termScalar (t : ℕ) : ℝˣ :=
  Units.mk0 (-((S.p : ℝ) ^ ((t : ℤ) - S.a))) (neg_ne_zero.mpr
    (zpow_ne_zero _ (by exact_mod_cast S.hp.ne_zero)))

/-- The factorization of `diag(p^t, 1) W⁻¹ σ` in `GL₂(ℝ)`. -/
theorem scaleP_mul_alGL_inv_mul_eq {c t : ℕ} (hct : c + t ≤ 3 * S.a) {σ m : SL(2, ℤ)}
    {Z : SL(2, ZMod S.M)}
    {m00' m11' : ℤ} (hm : MData S σ Z m m00' m11') (ρ : SL(2, ℤ))
    (hA : TauCeti.IsAtkinLehnerMatrix (S.p ^ c * S.M) (S.p ^ c)
        (alTermMatrix S c t m m00' m11' ρ)) :
    scaleP S t * (alGL S S.a)⁻¹ * (σ : GL (Fin 2) ℝ) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (termScalar S t) *
        TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA * (ρ : GL (Fin 2) ℝ) * scaleP S S.L *
          (scaleP S (S.L + c + t - S.a))⁻¹ := by
  have hL : S.L = 6 * S.a := rfl
  rw [eq_mul_inv_iff_mul_eq]
  have hmGL : ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ * (σ : GL (Fin 2) ℝ) =
      (m : GL (Fin 2) ℝ) := by
    rw [hm.hm, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, map_mul, map_inv]
  have hR : ((TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA * (ρ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (-(termMatrix S c t m m00' m11')).map ((↑) : ℤ → ℝ) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_atkinLehnerGL,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    calc (alTermMatrix S c t m m00' m11' ρ).map ((↑) : ℤ → ℝ) *
          (ρ : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)
        = (alTermMatrix S c t m m00' m11' ρ * (ρ : Matrix (Fin 2) (Fin 2) ℤ)).map
            (Int.castRingHom ℝ) := by
          rw [Matrix.map_mul]; rfl
      _ = _ := by rw [alTermMatrix_mul]; rfl
  have hLHS : scaleP S t * (alGL S S.a)⁻¹ * (σ : GL (Fin 2) ℝ) * scaleP S (S.L + c + t - S.a) =
      scaleP S t * (scaleP S S.a)⁻¹ * (m : GL (Fin 2) ℝ) * scaleP S (S.L + c + t - S.a) := by
    rw [alGL, _root_.mul_inv_rev, ← hmGL]; group
  have hassoc : Matrix.GeneralLinearGroup.scalar (Fin 2) (termScalar S t) *
      TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA * (ρ : GL (Fin 2) ℝ) * scaleP S S.L =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (termScalar S t) *
        ((TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA * (ρ : GL (Fin 2) ℝ)) * scaleP S S.L) := by
    simp only [mul_assoc]
  rw [hLHS, hassoc]
  have hP : (S.p : ℝ) ≠ 0 := by exact_mod_cast S.hp.ne_zero
  have h00 := hm.h00
  have h11 := hm.h11
  have hu : (S.p : ℝ) ^ ((t : ℤ) - S.a) = (S.p : ℝ) ^ t / (S.p : ℝ) ^ S.a := by
    rw [zpow_sub₀ hP, zpow_natCast, zpow_natCast]
  have hNu : (S.p : ℝ) ^ (S.L + c + t - S.a) * (S.p : ℝ) ^ S.a = (S.p : ℝ) ^ (S.L + c + t) := by
    rw [← pow_add]; congr 1; omega
  have hLat : (S.p : ℝ) ^ (S.L + S.a - t) * (S.p : ℝ) ^ t = (S.p : ℝ) ^ (S.L + S.a) := by
    rw [← pow_add]; congr 1; omega
  ext i j
  conv_rhs => rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hR,
    Matrix.GeneralLinearGroup.coe_scalar]
  conv_lhs => rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul]
  simp only [scaleP, TauCeti.coe_scaleGL, TauCeti.coe_inv_scaleGL,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, termMatrix, termScalar, Matrix.scalar_apply, hu, h00,
        h11,
      Matrix.vecMul, dotProduct]
  all_goals first
    | (simp [div_eq_mul_inv]; done)
    | (field_simp; linear_combination ((m 1 0 : ℤ) : ℝ) * hNu)
    | (field_simp; linear_combination (-(m11' : ℝ)) * hLat)
    | field_simp

/-! ### One term `V_{p^t} G ∣ W⁻¹ ∣ σ` -/

/-- Each term `V_{p^t} (twistNewform S χ) ∣ W⁻¹ ∣ σ` has the expected expansion. -/
theorem hasQExp_term {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) {c : ℕ}
    (hc : levelTw S χ = S.p ^ c * S.M)
    (hW₀ : TauCeti.IsAtkinLehnerMatrix (levelTw S χ) (S.p ^ c) (alMat S c)) (μ : ℂ)
    (hμ : ⇑(twistNewform S χ).toCuspForm ∣[(g.k : ℤ)] TauCeti.atkinLehnerGL (pow_pos S.hp.pos c)
        hW₀ =
      μ • ⇑(twistNewform S χ⁻¹).toCuspForm)
    {t : ℕ} (hct : c + t ≤ 3 * S.a) {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)} (hσ : IsMLift S Z σ) :
    HasQExp
        (⇑(twistNewform S χ).toCuspForm ∣[(g.k : ℤ)]
        (scaleP S t * (alGL S S.a)⁻¹ * (σ : GL (Fin 2) ℝ)))
      ((S.p ^ (S.L + 2 * S.a) * S.M : ℕ) : ℝ)
      (fun n => ((termScalar S t : ℝ) : ℂ) ^ ((g.k : ℤ) - 2) * μ *
        (((S.p ^ S.L : ℕ) : ℂ) ^ ((g.k : ℤ) - 1) * ((S.p ^ (S.L + c + t - S.a) : ℕ) : ℂ) ^
          (1 - (g.k : ℤ))) *
        spread (S.p ^ (S.L + 3 * S.a - c - t))
          (cuspCoeff S (twistNewform S χ⁻¹) (Hecke.conjD ((primeUnit S) ^ ((c : ℤ) + t - S.a)) Z))
              n) := by
  have hL : S.L = 6 * S.a := rfl
  set k : ℤ := (g.k : ℤ)
  set Zt := Hecke.conjD ((primeUnit S) ^ ((c : ℤ) + t - S.a)) Z
  obtain ⟨m, m00', m11', hm⟩ := exists_mData S hσ
  set ρ := liftM S Zt
  have hA := isAtkinLehnerMatrix_alTermMatrix S hct hm (redZ_liftM_p S Zt) (redZ_liftM S Zt)
  have hA' : TauCeti.IsAtkinLehnerMatrix (levelTw S χ) (S.p ^ c)
      (alTermMatrix S c t m m00' m11' ρ) := by
    rw [hc]; exact hA
  -- the Atkin–Lehner step
  have hAL : ⇑(twistNewform S χ).toCuspForm ∣[k] TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA =
      μ • ⇑(twistNewform S χ⁻¹).toCuspForm := by
    have h1 :=
        slash_atkinLehnerGL_eq_of_modEq S (twistNewform S χ) hc (nebP_twistNewform S χ hc) hA' hW₀
      (alTermMatrix_modEq S hct hm (redZ_liftM_p S Zt))
    rw [← hμ, ← h1]
    congr 1
    ext i j
    rw [TauCeti.coe_atkinLehnerGL, TauCeti.coe_atkinLehnerGL]
  -- the factorization
  have pAL : PosDet (TauCeti.atkinLehnerGL (pow_pos S.hp.pos c) hA) := by
    have := TauCeti.val_det_atkinLehnerGL_pos (pow_pos S.hp.pos c) hA
    simpa [PosDet, Matrix.GeneralLinearGroup.val_det_apply] using this
  have pρ := posDet_SL ρ
  have pL := posDet_scaleP S S.L
  have pN := (posDet_scaleP S (S.L + c + t - S.a)).inv
  rw [scaleP_mul_alGL_inv_mul_eq S hct hm ρ hA, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashAction.slash_mul, SlashAction.slash_mul, ModularForm.slash_scalar, smul_slash_pos pAL,
    smul_slash_pos pρ, smul_slash_pos pL, smul_slash_pos pN, hAL, smul_slash_pos pρ,
    smul_slash_pos pL, smul_slash_pos pN, smul_smul]
  -- the expansion
  have h1 :=
      hasQExp_cuspCoeff S (twistNewform S χ⁻¹) (c := c) (by rw [levelTw_inv]; exact hc) (by omega)
    ((isMLift_liftM S Zt).isMLiftAt S (by omega))
  have h2 :=
    ((h1.slash_scaleGL (S.p ^ S.L) k).slash_scaleGL_inv (S.p ^ (S.L + c + t - S.a)) k).widen
      (S.p ^ (3 * S.a - c - t))
  have hW : ((S.p ^ (3 * S.a - c - t) : ℕ) : ℝ) * (((S.p ^ (S.L + c + t - S.a) : ℕ) : ℝ) * S.M) =
      ((S.p ^ (S.L + 2 * S.a) * S.M : ℕ) : ℝ) := by
    rw [← mul_assoc]; push_cast; rw [← pow_add]; congr 2; omega
  rw [hW, spread_const_mul, spread_const_mul, spread_spread (pow_pos S.hp.pos _)
    (pow_pos S.hp.pos _), ← pow_add, show 3 * S.a - c - t + S.L = S.L + 3 * S.a - c - t by omega]
    at h2
  rw [← ModularForm.SL_slash] at *
  refine
      (h2.const_mul (((termScalar S t : ℝ) : ℂ) ^ (k - 2) * μ)).congr_fun (fun τ =>
      ?_) |>.congr_coeff
    ?_
  · rfl
  · funext n; ring

/-- **The coefficients of `twistG S χ ∣ W⁻¹` at the `M`-cusps**:
`E(e) · ω(n') · newformCuspCoeff S (conjD (w e) Z) n'`, with `w` independent of `χ`. -/
theorem term_formula : ∃ w : ℕ → (ZMod S.M)ˣ, ∀ (j : ℕ) (χ : DirichletCharacter ℂ (S.p ^ j)),
    j < S.a → ∃ (E : ℕ → ℂ) (ω : ℕ → ℂ), (∀ n, ¬ S.p ∣ n → ‖ω n‖ = 1) ∧
      ∀ (Z : SL(2, ZMod S.M)) (σ : SL(2, ℤ)), IsMLift S Z σ →
        HasQExp ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ) g.q
          (fun n => if n = 0 then 0 else
            E (n.factorization S.p) * ω (n / S.p ^ n.factorization S.p) *
              newformCuspCoeff S (Hecke.conjD (w (n.factorization S.p)) Z)
                  (n / S.p ^ n.factorization S.p)) := by
  have hL : S.L = 6 * S.a := rfl
  refine ⟨fun e => (primeUnit S) ^ ((S.a : ℤ) - e), fun j χ hj => ?_⟩
  set k : ℤ := (g.k : ℤ)
  obtain ⟨T, e, he0, hT, hsum⟩ := twistG_eq_sum S χ
  obtain ⟨c, hc, hcle⟩ := exists_levelTw S χ
  have hcf : (levelTw S χ).factorization S.p = c := by
    rw [hc, Nat.factorization_mul (pow_ne_zero _ S.hp.ne_zero) (NeZero.ne S.M), Finsupp.add_apply,
      S.hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd S.hpM, add_zero]
  rw [hcf] at hT
  have hW₀ : TauCeti.IsAtkinLehnerMatrix (levelTw S χ) (S.p ^ c) (alMat S c) := by
    rw [hc]; exact isAtkinLehnerMatrix_alMat S (by omega)
  obtain ⟨μ, hμ⟩ := slash_al_twistNewform S χ hc hW₀
  set G' := twistNewform S χ⁻¹
  -- the constants
  let Ct : ℕ → ℂ := fun t => e t * ((S.p ^ t : ℕ) : ℂ) ^ (1 - k) *
    (((termScalar S t : ℝ) : ℂ) ^ (k - 2) * μ *
      (((S.p ^ S.L : ℕ) : ℂ) ^ (k - 1) * ((S.p ^ (S.L + c + t - S.a) : ℕ) : ℂ) ^ (1 - k)))
  let v : ℕ → ℕ := fun t => S.L + 3 * S.a - c - t
  let E : ℕ → ℂ := fun ee => (∑ t ∈ Finset.range (T + 1), Ct t *
      (if v t ≤ S.L + S.a + ee then
        (qExpansion 1 G'.toCuspForm).coeff (S.p ^ (S.L + S.a + ee - v t)) else 0)) *
      ((χ⁻¹) (S.M : ZMod (S.p ^ j)))⁻¹
  refine ⟨E, fun n => (χ⁻¹) n, fun n hn => ?_, fun Z σ hσ => ?_⟩
  · have hcop : Nat.Coprime n (S.p ^ j) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd S.hp).mpr hn)))
    have := (χ⁻¹).unit_norm_eq_one (ZMod.unitOfCoprime n hcop)
    rwa [ZMod.coe_unitOfCoprime] at this
  have hct : ∀ t ∈ Finset.range (T + 1), c + t ≤ 3 * S.a := fun t ht => by
    have := Finset.mem_range.mp ht; omega
  -- `twistG` as a sum of slashes of `G`
  have htw : ⇑(twistG S χ) = ∑ t ∈ Finset.range (T + 1),
      (e t * ((S.p ^ t : ℕ) : ℂ) ^ (1 - k)) • (⇑(twistNewform S χ).toCuspForm ∣[k] scaleP S t) := by
    funext τ
    rw [hsum τ, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have h :=
        congrFun (TauCeti.smul_slash_scaleGL_eq (d := S.p ^ t) k ⇑(twistNewform S χ).toCuspForm) τ
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [scaleP, mul_assoc, h]
  have hfun : (⇑(twistG S χ) ∣[k] (alGL S S.a)⁻¹) ∣[k] σ = ∑ t ∈ Finset.range (T + 1),
      (e t * ((S.p ^ t : ℕ) : ℂ) ^ (1 - k)) •
        (⇑(twistNewform S χ).toCuspForm ∣[k]
            (scaleP S t * (alGL S S.a)⁻¹ * (σ : GL (Fin 2) ℝ))) := by
    rw [htw, SlashAction.sum_slash, ModularForm.SL_slash, SlashAction.sum_slash]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [smul_slash_pos (posDet_alGL S S.a).inv, smul_slash_pos (posDet_SL σ),
      ← SlashAction.slash_mul, ← SlashAction.slash_mul, mul_assoc]
  -- the expansion at width `p^{L+2a} M`
  set Zt : ℕ → SL(2, ZMod S.M) := fun t => Hecke.conjD ((primeUnit S) ^ ((c : ℤ) + t - S.a)) Z
  set cstar : ℕ → ℂ := fun N => ∑ t ∈ Finset.range (T + 1),
    Ct t * spread (S.p ^ v t) (cuspCoeff S G' (Zt t)) N
  have hstar : HasQExp ((⇑(twistG S χ) ∣[k] (alGL S S.a)⁻¹) ∣[k] σ)
      ((S.p ^ (S.L + 2 * S.a) * S.M : ℕ) : ℝ) cstar := by
    rw [hfun]
    refine (HasQExp.sum _ (fun t ht => ((hasQExp_term S χ hc hW₀ μ hμ (hct t ht) hσ).const_mul
      (e t * ((S.p ^ t : ℕ) : ℂ) ^ (1 - k))))).congr_fun (fun τ => ?_) |>.congr_coeff ?_
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
    · funext N
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [Ct, v, Zt]
      ring
  -- comparison with the width-`q` expansion
  obtain ⟨cq, hcq⟩ := exists_hasQExp_twistG_slash S χ hj.le σ
  have hWq :
      ((S.p ^ (S.L + S.a) : ℕ) : ℝ) * (g.q : ℝ) = ((S.p ^ (S.L + 2 * S.a) * S.M : ℕ) : ℝ) := by
    rw [S.hqM]; push_cast; rw [← mul_assoc, ← pow_add]; congr 2; omega
  have hcq' := hcq.widen (S.p ^ (S.L + S.a))
  rw [hWq] at hcq'
  have hWpos : (0 : ℝ) < ((S.p ^ (S.L + 2 * S.a) * S.M : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have huniq := hcq'.unique hWpos hstar
  have hcqn : ∀ n, cq n = cstar (S.p ^ (S.L + S.a) * n) := fun n => by
    rw [← huniq, spread_mul_self (pow_pos S.hp.pos _)]
  have hc' : levelTw S χ⁻¹ = S.p ^ c * S.M := by rw [levelTw_inv]; exact hc
  have hcL : c ≤ S.L := by omega
  refine hcq.congr_coeff (funext fun n => ?_)
  rw [hcqn]
  split_ifs with hn0
  · subst hn0
    simp only [cstar, mul_zero, spread_zero, cuspCoeff_zero S G' hc' hcL, Finset.sum_const_zero]
  set ee := n.factorization S.p
  set n' := n / S.p ^ ee
  have hn' : ¬ S.p ∣ n' := Nat.not_dvd_ordCompl S.hp hn0
  have hn_eq : S.p ^ (S.L + S.a) * n = S.p ^ (S.L + S.a + ee) * n' := by
    rw [pow_add (S.p) (S.L + S.a) ee, mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
  set X : ℂ := ((χ⁻¹) (S.M : ZMod (S.p ^ j)))⁻¹ * (χ⁻¹) n' *
    newformCuspCoeff S (Hecke.conjD ((primeUnit S) ^ ((S.a : ℤ) - ee)) Z) n'
  have hterm : ∀ t ∈ Finset.range (T + 1),
      Ct t * spread (S.p ^ v t) (cuspCoeff S G' (Zt t)) (S.p ^ (S.L + S.a + ee) * n') =
        Ct t * (if v t ≤ S.L + S.a + ee then
          (qExpansion 1 G'.toCuspForm).coeff (S.p ^ (S.L + S.a + ee - v t)) else 0) * X := by
    intro t ht
    have hct' := hct t ht
    rw [spread_pow_mul S.hp _ _ _ hn']
    split_ifs with hv
    · rw [cuspCoeff_prime_pow_mul S G' hc' hcL _ _ hn', Hecke.conjD_conjD, ← _root_.zpow_add]
      have hexp : -((S.L + S.a + ee - v t : ℕ) : ℤ) + ((c : ℤ) + t - S.a) = (S.a : ℤ) - ee := by
        simp only [v] at hv ⊢
        push_cast [hv, show S.L + 3 * S.a - c - t ≤ S.L + 3 * S.a by omega]
        omega
      rw [hexp, cuspCoeff_twistNewform S hj χ⁻¹ _ hn']
      ring
    · simp
  rw [hn_eq]
  change (∑ t ∈ Finset.range (T + 1), Ct t * spread (S.p ^ v t) (cuspCoeff S G' (Zt t))
    (S.p ^ (S.L + S.a + ee) * n')) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  simp only [E, X]
  ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
