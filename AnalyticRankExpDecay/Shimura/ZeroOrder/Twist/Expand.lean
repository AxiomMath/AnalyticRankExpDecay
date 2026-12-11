module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistSpan

import AnalyticRankExpDecay.Twists.Primitive.Local
import Mathlib.Tactic.TypeStar

/-!
# The middle cells: `g ∣ [[1, 0], [p^b u, 1]]` through twists

Let `1 ≤ b < a`, `j = a - b`, `p ∤ u`, and `W = alGL S a`, with `g ∣ W = λ g`. Modulo `q`,
`liftP (lowerUnip (p^b u)) · liftM Y ≡ sLift T^{-p^b u} sLift⁻¹ · σ` with an `M`-lift `σ` of
`[[1, p^b u], [0, 1]] Y`, and `sLift T^{-p^b u} sLift⁻¹ = W [[1, -u/p^j], [0, 1]] W⁻¹`. So
`g ∣ (…) = λ · g(· - u/p^j) ∣ W⁻¹ ∣ σ`. Finite Fourier analysis on `(ℤ/p^j)ˣ`, with `a(p n) = 0`
(`p² ∣ q`), expands the translate into twists:
`g(· - u/p^j) = φ(p^j)⁻¹ ∑_χ χ(-u) 𝔤(χ) twistG S χ`, `𝔤(χ)` a Gauss sum (`twistGaussSum`). Comparing
width-`q` coefficients gives the coefficients of `g` at the middle cells.

## Main definitions

* `twistGaussSum χ`: the Gauss sum `∑_{v ∈ (ℤ/p^j)ˣ} χ(v)⁻¹ e(v/p^j)`.

## Main results

* `slashCoeff_cell`: the width-`q` coefficients of `g ∣ (liftP (lowerUnip (p^b u)) · liftM Y)` as a
  sum over the characters modulo `p^j` of those of `twistG S χ ∣ W⁻¹ ∣ σ`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- `𝔤(χ) = ∑_{v ∈ (ℤ/p^j)ˣ} χ(v)⁻¹ e(v/p^j)`. -/
def twistGaussSum {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) : ℂ :=
  ∑ v : (ZMod (S.p ^ j))ˣ, (χ (v : ZMod (S.p ^ j)))⁻¹ *
    cexp (2 * Real.pi * Complex.I * ((v : ZMod (S.p ^ j)).val : ℂ) / ((S.p ^ j : ℕ) : ℂ))

/-! ### Reductions modulo `p^a` and `M` -/

private theorem slmap_apply {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (x : SL(2, R)) (i j : Fin 2) : Matrix.SpecialLinearGroup.map f x i j = f (x i j) := rfl

private theorem slmap_coe_apply {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (x : SL(2, R)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map f x : SL(2, R')) : Matrix (Fin 2) (Fin 2) R') i j =
      f ((x : Matrix (Fin 2) (Fin 2) R) i j) := rfl

private theorem coe_sMat (R : Type*) [CommRing R] :
    ((sMat R : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, 0] := rfl

private theorem coe_upperUnip {R : Type*} [CommRing R] (t : R) :
    ((upperUnip t : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, t; 0, 1] := rfl

private theorem coe_lowerUnip {R : Type*} [CommRing R] (t : R) :
    ((lowerUnip t : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; t, 1] := rfl

private theorem dvd_mul_inv_one_zero {N : ℕ} {x y : SL(2, ℤ)} (h : redZ N x = redZ N y) :
    (N : ℤ) ∣ (x * y⁻¹) 1 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : redZ N (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have := congrArg (fun z : SL(2, ZMod N) => z 1 0) h1
  simp only [slmap_apply] at this
  simpa using this

private theorem slash_eq_of_redZ {x y : SL(2, ℤ)} (hp : redZ (S.p ^ S.a) x = redZ (S.p ^ S.a) y)
    (hM : redZ S.M x = redZ S.M y) : ⇑g.f ∣[(g.k : ℤ)] x = ⇑g.f ∣[(g.k : ℤ)] y := by
  have hq : (g.q : ℤ) ∣ (x * y⁻¹) 1 0 := by
    rw [S.hqM, Nat.cast_mul]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr (S.coprime_pow_M S.a))
      (dvd_mul_inv_one_zero hp) (dvd_mul_inv_one_zero hM)
  have hγ : x * y⁻¹ ∈ CongruenceSubgroup.Gamma0 g.q :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq)
  conv_lhs => rw [show x = (x * y⁻¹) * y by group]
  rw [SlashAction.slash_mul, Hecke.slash_Gamma0 g hγ]

private theorem redZ_of_dvd {N N' : ℕ} (h : N ∣ N') (x : SL(2, ℤ)) :
    redZ N x = Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod N)) (redZ N' x) := by
  ext i j
  simp [slmap_apply]

private theorem pa_dvd_pL : S.p ^ S.a ∣ S.p ^ S.L :=
  pow_dvd_pow _ (by unfold Setup.L; omega)

private theorem redZ_pa_liftM (Z : SL(2, ZMod S.M)) : redZ (S.p ^ S.a) (liftM S Z) = 1 := by
  rw [redZ_of_dvd (pa_dvd_pL S), redZ_liftM_p, map_one]

private theorem redZ_pa_sLift : redZ (S.p ^ S.a) (sLift S) = sMat (ZMod (S.p ^ S.a)) := by
  rw [redZ_of_dvd (pa_dvd_pL S), redZ_sLift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_sMat, slmap_coe_apply, ZMod.cast_one (pa_dvd_pL S), ZMod.cast_neg (pa_dvd_pL S)]

private theorem redZ_T_zpow (N : ℕ) (r : ℤ) :
    redZ N (ModularGroup.T ^ r) = upperUnip (r : ZMod N) := by
  ext i j
  rw [slmap_coe_apply, ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [coe_upperUnip]

/-- `g ∣ (liftP (lowerUnip m) · liftM Y) = g ∣ (sLift T^{-m} sLift⁻¹ · liftM (upperUnip m · Y))`. -/
private theorem slash_cell_eq (m : ℕ) (Y : SL(2, ZMod S.M)) :
    ⇑g.f ∣[(g.k : ℤ)] (liftP S (lowerUnip (m : ZMod (S.p ^ S.a))) * liftM S Y) =
      ⇑g.f ∣[(g.k : ℤ)] (sLift S * ModularGroup.T ^ (-(m : ℤ)) * (sLift S)⁻¹ *
        liftM S (upperUnip (m : ZMod S.M) * Y)) := by
  apply slash_eq_of_redZ S
  · simp only [map_mul, map_inv, redZ_liftP, redZ_pa_liftM, redZ_pa_sLift, redZ_T_zpow, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_sMat, coe_upperUnip, coe_lowerUnip, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  · simp only [map_mul, map_inv, redZ_liftP_M, redZ_liftM, redZ_sLift_M, redZ_T_zpow, one_mul,
      inv_one, mul_one]
    rw [← mul_assoc]
    convert (one_mul Y).symm using 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_upperUnip, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The conjugation `W U(s) W⁻¹ = sLift U(p^a s) sLift⁻¹` -/

open Matrix.GeneralLinearGroup (upperRightHom) in
private theorem scaleP_mul_upperRight (t : ℕ) (s : ℝ) :
    scaleP S t * upperRightHom s = upperRightHom ((S.p : ℝ) ^ t * s) * scaleP S t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.upperRightHom_apply]

open Matrix.GeneralLinearGroup (upperRightHom) in
private theorem alGL_conj (s : ℝ) :
    alGL S S.a * upperRightHom s * (alGL S S.a)⁻¹ =
      ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ) * upperRightHom ((S.p : ℝ) ^ S.a * s) *
        ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ := by
  have h := scaleP_mul_upperRight S S.a s
  simp only [alGL, _root_.mul_inv_rev, mul_assoc]
  rw [← mul_assoc (scaleP S S.a), h, mul_assoc, mul_inv_cancel_left]

open Matrix.GeneralLinearGroup (upperRightHom) in
private theorem mapGL_conj (r : ℤ) :
    Matrix.SpecialLinearGroup.mapGL ℝ (sLift S * ModularGroup.T ^ r * (sLift S)⁻¹) =
      ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ) * upperRightHom (r : ℝ) *
        ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ := by
  rw [map_mul, map_mul, map_inv, TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

private theorem det_alGL_inv_pos :
    0 < (((alGL S S.a)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val, inv_pos,
    alGL, map_mul, Units.val_mul]
  have h1 : ((((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)).det : ℝ) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
  rw [h1, one_mul]
  exact TauCeti.val_det_scaleGL_pos

open Matrix.GeneralLinearGroup (upperRightHom) in
/-- `(g ∣ U(s)) ∣ W⁻¹ = λ⁻¹ · g ∣ (sLift T^r sLift⁻¹)` when `p^a s = r`. -/
private theorem slash_upperRight_alGL_inv (s : ℝ) (r : ℤ) (hr : (S.p : ℝ) ^ S.a * s = r) :
    (⇑g.f ∣[(g.k : ℤ)] upperRightHom s) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹ =
      (alEig S)⁻¹ • (⇑g.f ∣[(g.k : ℤ)] (sLift S * ModularGroup.T ^ r * (sLift S)⁻¹)) := by
  have hW : ⇑g.f = alEig S • (⇑g.f ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) := by
    have h := congrArg (fun F => F ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) (slash_alGL S)
    simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
      ModularForm.smul_slash_of_det_pos _ (det_alGL_inv_pos S)] at h
    exact h
  have hinv : ⇑g.f ∣[(g.k : ℤ)] (alGL S S.a)⁻¹ = (alEig S)⁻¹ • ⇑g.f := by
    calc ⇑g.f ∣[(g.k : ℤ)] (alGL S S.a)⁻¹
        = (alEig S)⁻¹ • (alEig S • (⇑g.f ∣[(g.k : ℤ)] (alGL S S.a)⁻¹)) := by
          rw [smul_smul, inv_mul_cancel₀ (alEig_ne_zero S), one_smul]
      _ = (alEig S)⁻¹ • ⇑g.f := by rw [← hW]
  rw [← SlashAction.slash_mul,
    show upperRightHom s * (alGL S S.a)⁻¹ =
      (alGL S S.a)⁻¹ * (alGL S S.a * upperRightHom s * (alGL S S.a)⁻¹) by group,
    SlashAction.slash_mul, hinv, alGL_conj, hr, ← mapGL_conj,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_smul_slash]

/-! ### The expansion of each twist after `W⁻¹ ∣ σ` -/

/-- Each `twistG S χ ∣ W⁻¹ ∣ σ` has a width-`q` expansion: `twistG` is a combination of
translates `g(· + v/p^j)`, and `g(· + v/p^j) ∣ W⁻¹ = λ⁻¹ g ∣ (sLift T^{p^b v} sLift⁻¹)`. -/
private theorem hasQExp_twist_slash (b : ℕ) {j : ℕ} (hab : S.a = b + j)
    (χ : DirichletCharacter ℂ (S.p ^ j)) (σ : SL(2, ℤ)) :
    HasQExp ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ) g.q
      (fun n => ((S.p ^ j : ℕ) : ℂ)⁻¹ * ∑ v : ZMod (S.p ^ j), ZMod.dft (fun x => χ x) v *
        ((alEig S)⁻¹ * Hecke.slashCoeff g
          (sLift S * ModularGroup.T ^ (((S.p ^ b * v.val : ℕ) : ℤ)) * (sLift S)⁻¹ * σ) n)) := by
  have hfun : ⇑(twistG S χ) = ((S.p ^ j : ℕ) : ℂ)⁻¹ • ∑ v : ZMod (S.p ^ j),
      ZMod.dft (fun x => χ x) v • (⇑g.f ∣[(g.k : ℤ)]
        Matrix.GeneralLinearGroup.upperRightHom ((v.val : ℝ) / ((S.p ^ j : ℕ) : ℝ))) := by
    funext τ
    simp only [twistG, CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      TauCeti.ModularForm.slash_upperRightHom_apply, coe_toGamma1]
  have hv : ∀ v : ZMod (S.p ^ j), (⇑g.f ∣[(g.k : ℤ)]
      Matrix.GeneralLinearGroup.upperRightHom ((v.val : ℝ) / ((S.p ^ j : ℕ) : ℝ))) ∣[(g.k : ℤ)]
        (alGL S S.a)⁻¹ = (alEig S)⁻¹ • (⇑g.f ∣[(g.k : ℤ)]
          (sLift S * ModularGroup.T ^ (((S.p ^ b * v.val : ℕ) : ℤ)) * (sLift S)⁻¹)) := by
    intro v
    apply slash_upperRight_alGL_inv
    have hp : (S.p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr S.hp.ne_zero)
    push_cast
    rw [hab, pow_add]
    field_simp
  rw [hfun]
  simp only [ModularForm.smul_slash_of_det_pos _ (det_alGL_inv_pos S), SlashAction.sum_slash, hv,
    ModularForm.SL_smul_slash, ← SlashAction.slash_mul]
  refine ((HasQExp.sum Finset.univ (fun v _ =>
    ((hasQExp_slashCoeff g
        (sLift S * ModularGroup.T ^ (((S.p ^ b * v.val : ℕ) : ℤ)) * (sLift S)⁻¹ * σ)).const_mul
      (alEig S)⁻¹).const_mul (ZMod.dft (fun x => χ x) v))).const_mul _).congr_fun ?_
  intro τ
  simp [Finset.sum_apply]

/-! ### Finite Fourier analysis: `g(· - u/p^j)` as a combination of the twists -/

/-- `a(n) = 0` for `p ∣ n` (`p² ∣ q`). -/
private theorem coeff_eq_zero_of_dvd {n : ℕ} (hn : S.p ∣ n) : (qExpansion 1 ⇑g.f).coeff n = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hpq : S.p ∣ g.q := by
    rw [S.hqM]; exact (dvd_pow_self _ (by have := S.ha; omega)).mul_right _
  have hfac : 2 ≤ g.q.factorization S.p := by
    rw [← S.hp.pow_dvd_iff_le_factorization (NeZero.ne g.q), S.hqM]
    exact (pow_dvd_pow _ S.ha).mul_right _
  rw [AnalyticRankExpDecay.qExpansion_coeff_prime_mul_of_dvd g S.hp hpq,
    AnalyticRankExpDecay.coeff_prime_eq_zero_of_two_le_factorization g S.hp hfac, zero_mul]

private theorem char_inv_unit {N : ℕ} (χ : DirichletCharacter ℂ N) (v : (ZMod N)ˣ) :
    (χ (v : ZMod N))⁻¹ = χ ((v : ZMod N)⁻¹) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit _ v.isUnit, map_one]

private theorem sum_char_mul_twistGaussSum {j : ℕ} (w : (ZMod (S.p ^ j))ˣ) :
    ∑ χ : DirichletCharacter ℂ (S.p ^ j), χ (w : ZMod (S.p ^ j)) * twistGaussSum S χ =
      (Nat.totient (S.p ^ j) : ℂ) * cexp (2 * Real.pi * Complex.I *
        ((w : ZMod (S.p ^ j)).val : ℂ) / ((S.p ^ j : ℕ) : ℂ)) := by
  simp only [twistGaussSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ v : (ZMod (S.p ^ j))ˣ, ∑ χ : DirichletCharacter ℂ (S.p ^ j),
      χ (w : ZMod (S.p ^ j)) * ((χ (v : ZMod (S.p ^ j)))⁻¹ * cexp (2 * Real.pi * Complex.I *
        ((v : ZMod (S.p ^ j)).val : ℂ) / ((S.p ^ j : ℕ) : ℂ))) =
      (if (v : ZMod (S.p ^ j)) = w then (Nat.totient (S.p ^ j) : ℂ) else 0) *
        cexp (2 * Real.pi * Complex.I * ((v : ZMod (S.p ^ j)).val : ℂ) / ((S.p ^ j : ℕ) : ℂ)) := by
    intro v
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (w : ZMod (S.p ^ j)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [char_inv_unit]
    ring
  simp only [key, ite_mul, zero_mul, Units.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_coeff_eq {j : ℕ} {u : ℕ} (hu : ¬ S.p ∣ u) {n : ℕ} (hn : ¬ S.p ∣ n) :
    ∑ χ : DirichletCharacter ℂ (S.p ^ j), (Nat.totient (S.p ^ j) : ℂ)⁻¹ *
        χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ * χ (n : ZMod (S.p ^ j)) =
      cexp (2 * Real.pi * Complex.I * (((-(u * n : ℤ)) : ℤ) : ℂ) / ((S.p ^ j : ℕ) : ℂ)) := by
  have hcop : Nat.Coprime (u * n) (S.p ^ j) :=
    Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.mpr
      ⟨((Nat.Prime.coprime_iff_not_dvd S.hp).mpr hu).symm,
        ((Nat.Prime.coprime_iff_not_dvd S.hp).mpr hn).symm⟩)
  set w : (ZMod (S.p ^ j))ˣ := -ZMod.unitOfCoprime (u * n) hcop with hw_def
  have hw : (w : ZMod (S.p ^ j)) = -(u : ZMod (S.p ^ j)) * n := by
    simp [w, ZMod.coe_unitOfCoprime]
  have hφ : (Nat.totient (S.p ^ j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos S.hp.pos _)).ne'
  have h1 : ∀ χ : DirichletCharacter ℂ (S.p ^ j), (Nat.totient (S.p ^ j) : ℂ)⁻¹ *
      χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ * χ (n : ZMod (S.p ^ j)) =
      (Nat.totient (S.p ^ j) : ℂ)⁻¹ * (χ (w : ZMod (S.p ^ j)) * twistGaussSum S χ) := by
    intro χ; rw [hw, map_mul]; ring
  rw [Finset.sum_congr rfl (fun χ _ => h1 χ), ← Finset.mul_sum, sum_char_mul_twistGaussSum,
      ← mul_assoc,
    inv_mul_cancel₀ hφ, one_mul, ← ZMod.toCircle_apply, ← ZMod.toCircle_intCast]
  congr 2
  rw [hw]
  push_cast
  ring

open Matrix.GeneralLinearGroup (upperRightHom) in
/-- `g(τ - u/p^j) = ∑_χ φ(p^j)⁻¹ χ(-u) 𝔤(χ) twistG S χ (τ)`: compare `q`-expansions, using
`∑_χ χ(-u n) 𝔤(χ) = φ(p^j) e(-u n/p^j)` for `p ∤ n` and `a(n) = 0` for `p ∣ n`. -/
private theorem translate_eq_sum {j : ℕ} {u : ℕ} (hu : ¬ S.p ∣ u) (τ : ℍ) :
    g.f ((-(u : ℝ) / ((S.p ^ j : ℕ) : ℝ)) +ᵥ τ) = ∑ χ : DirichletCharacter ℂ (S.p ^ j),
      ((Nat.totient (S.p ^ j) : ℂ)⁻¹ * χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ) * twistG S χ
          τ := by
  set t : ℝ := -(u : ℝ) / ((S.p ^ j : ℕ) : ℝ) with ht
  have h1 : HasSum (fun n => (qExpansion 1 ⇑g.f).coeff n *
      Function.Periodic.qParam 1 ((t +ᵥ τ : ℍ) : ℂ) ^ n) (g.f (t +ᵥ τ)) :=
    ModularForm.hasSum_qExpansion (f := g.f) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map g.q) _
  have h2 : ∀ χ : DirichletCharacter ℂ (S.p ^ j), HasSum (fun n : ℕ =>
      (χ (n : ZMod (S.p ^ j)) * (qExpansion 1 ⇑g.f).coeff n) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) (twistG S χ τ) := by
    intro χ
    have : Fact (IsCusp OnePoint.infty ((Gamma1 (g.q * S.p ^ j * S.p ^ j)).map (mapGL ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _)⟩
    have h := ModularForm.hasSum_qExpansion (f := twistG S χ) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
    have hc : ∀ n, (qExpansion 1 ⇑(twistG S χ)).coeff n =
        χ (n : ZMod (S.p ^ j)) * (qExpansion 1 ⇑g.f).coeff n := fun n => by
      rw [twistG, CuspForm.qExpansion_twist_coeff]; rfl
    simpa only [hc] using h
  have h3 := hasSum_sum (s := Finset.univ) (fun χ _ => (h2 χ).mul_left
    ((Nat.totient (S.p ^ j) : ℂ)⁻¹ * χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ))
  refine h1.unique ?_
  convert h3 using 1
  funext n
  have hshift : Function.Periodic.qParam 1 ((t +ᵥ τ : ℍ) : ℂ) =
      cexp (2 * Real.pi * Complex.I * t) * Function.Periodic.qParam 1 (τ : ℂ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.coe_vadd,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift, mul_pow, ← Complex.exp_nat_mul]
  by_cases hn : S.p ∣ n
  · simp [coeff_eq_zero_of_dvd S hn]
  · rw [show (∑ χ : DirichletCharacter ℂ (S.p ^ j), (Nat.totient (S.p ^ j) : ℂ)⁻¹ *
        χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ * (χ (n : ZMod (S.p ^ j)) *
          (qExpansion 1 ⇑g.f).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)) =
        (∑ χ : DirichletCharacter ℂ (S.p ^ j), (Nat.totient (S.p ^ j) : ℂ)⁻¹ *
          χ (-(u : ZMod (S.p ^ j))) * twistGaussSum S χ * χ (n : ZMod (S.p ^ j))) *
          ((qExpansion 1 ⇑g.f).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun χ _ => by ring),
      sum_coeff_eq S hu hn]
    have he : cexp (n * (2 * Real.pi * Complex.I * t)) =
        cexp (2 * Real.pi * Complex.I * (((-(u * n : ℤ)) : ℤ) : ℂ) / ((S.p ^ j : ℕ) : ℂ)) := by
      congr 1
      rw [ht]
      push_cast
      ring
    rw [he]
    ring

/-! ### The middle cell -/

/-- **The cells** `b < a` (used for the middle cells `1 ≤ b < a`): the coefficients of
`g ∣ (liftP (lowerUnip (p^b u)) · liftM Y)`
through the twists of `g` by the characters modulo `p^{a-b}`. -/
theorem slashCoeff_cell {b : ℕ} (hba : b < S.a) {u : ℕ} (hu : ¬ S.p ∣ u)
    (Y : SL(2, ZMod S.M)) :
    ∃ σ : SL(2, ℤ), IsMLift S (upperUnip ((S.p ^ b * u : ℕ) : ZMod S.M) * Y) σ ∧ ∀ n,
      Hecke.slashCoeff g (liftP S (lowerUnip ((S.p ^ b * u : ℕ) : ZMod (S.p ^ S.a))) * liftM S Y)
          n =
        ∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
          alEig S / (Nat.totient (S.p ^ (S.a - b)) : ℂ) * χ (-(u : ZMod (S.p ^ (S.a - b)))) *
            twistGaussSum S χ * qCoeff ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ)
                g.q n := by
  have hab : S.a = b + (S.a - b) := by omega
  set σ : SL(2, ℤ) := liftM S (upperUnip ((S.p ^ b * u : ℕ) : ZMod S.M) * Y) with hσ
  refine ⟨σ, isMLift_liftM S _, ?_⟩
  -- the coefficient of each twist
  have hE := fun χ : DirichletCharacter ℂ (S.p ^ (S.a - b)) => hasQExp_twist_slash S b hab χ σ
  -- `g ∣ U(-u/p^j)` is the combination of twists
  have hU : ⇑g.f ∣[(g.k : ℤ)] Matrix.GeneralLinearGroup.upperRightHom
      (-(u : ℝ) / ((S.p ^ (S.a - b) : ℕ) : ℝ)) =
      ∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
        ((Nat.totient (S.p ^ (S.a - b)) : ℂ)⁻¹ * χ (-(u : ZMod (S.p ^ (S.a - b)))) * twistGaussSum S
            χ) •
          ⇑(twistG S χ) := by
    funext τ
    rw [TauCeti.ModularForm.slash_upperRightHom_apply, translate_eq_sum S hu τ]
    simp [Finset.sum_apply]
  -- `g ∣ (sLift T^{-p^b u} sLift⁻¹) = λ (g ∣ U(-u/p^j)) ∣ W⁻¹`
  have hB : ⇑g.f ∣[(g.k : ℤ)]
      (sLift S * ModularGroup.T ^ (-((S.p ^ b * u : ℕ) : ℤ)) * (sLift S)⁻¹) =
      alEig S • ((⇑g.f ∣[(g.k : ℤ)] Matrix.GeneralLinearGroup.upperRightHom
        (-(u : ℝ) / ((S.p ^ (S.a - b) : ℕ) : ℝ))) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) := by
    have hp : (S.p : ℝ) ^ (S.a - b) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr S.hp.ne_zero)
    rw [slash_upperRight_alGL_inv S _ (-((S.p ^ b * u : ℕ) : ℤ)) (by
        push_cast
        rw [show (S.p : ℝ) ^ S.a = (S.p : ℝ) ^ b * (S.p : ℝ) ^ (S.a - b) by
          rw [← pow_add, Nat.add_sub_cancel' hba.le]]
        field_simp), smul_smul, mul_inv_cancel₀ (alEig_ne_zero S), one_smul]
  have hx : ⇑g.f ∣[(g.k : ℤ)]
      (liftP S (lowerUnip ((S.p ^ b * u : ℕ) : ZMod (S.p ^ S.a))) * liftM S Y) =
      ∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
        (alEig S * ((Nat.totient (S.p ^ (S.a - b)) : ℂ)⁻¹ * χ (-(u : ZMod (S.p ^ (S.a - b)))) *
          twistGaussSum S χ)) • ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ) := by
    rw [slash_cell_eq S (S.p ^ b * u) Y, SlashAction.slash_mul, hB, hU]
    simp only [ModularForm.SL_smul_slash, ModularForm.smul_slash_of_det_pos _ (det_alGL_inv_pos S),
      SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    rfl
  have hall := (HasQExp.sum Finset.univ (fun χ _ => (hE χ).const_mul
    (alEig S * ((Nat.totient (S.p ^ (S.a - b)) : ℂ)⁻¹ * χ (-(u : ZMod (S.p ^ (S.a - b)))) *
      twistGaussSum S χ)))).congr_fun (ψ := ⇑g.f ∣[(g.k : ℤ)]
        (liftP S (lowerUnip ((S.p ^ b * u : ℕ) : ZMod (S.p ^ S.a))) * liftM S Y))
    (fun τ => by rw [hx]; simp [Finset.sum_apply])
  have hcc := (hasQExp_slashCoeff g _).unique (Hecke.q_pos g) hall
  have hq := fun χ : DirichletCharacter ℂ (S.p ^ (S.a - b)) => (hE χ).qCoeff_eq (Hecke.q_pos g)
  intro n
  rw [hcc]
  simp only [hq]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
