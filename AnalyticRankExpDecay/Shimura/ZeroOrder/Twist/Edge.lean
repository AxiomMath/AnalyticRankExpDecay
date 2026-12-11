module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCusp

import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCuspHecke.Basic

/-!
# The two edge cells

The cells `b = a` and `b = 0` of `SL₂(ℤ/p^a)` need no twists.

* `b = a` (`x_p = 1`): `liftP 1 · liftM Y ≡ liftM Y (mod q)`, and for `p ∤ n` the coefficient
  `cc g (liftM Y) (p^e n)` is `[e = a] newformCuspCoeff S Y n`, since
  `newformCuspCoeff S Y (p m) = 0`.
* `b = 0` (`x_p = [[0, -1], [1, 0]]`): `liftP sMat ≡ sLift (mod q)` and
  `g ∣ sLift = λ g ∣ diag(p^a, 1)⁻¹`.
  Moving `liftM Y` past `diag(p^a, 1)⁻¹` conjugates it to an `M`-lift of `conjD (p^a) Y`, so
  `g ∣ sLift liftM Y` is a constant times the dilation by `1/p^a` of a function with width-`M`
  expansion `newformCuspCoeff S (conjD (p^a) Y)`. Its coefficient at `p^e n` (`p ∤ n`) is
  `[e = 0] κ newformCuspCoeff S (conjD w Y) n`.

## Main results

* `slashCoeff_cell_top`: the coefficients at the cell `b = a`.
* `exists_slashCoeff_cell_zero`: the coefficients at the cell `b = 0`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- Congruence modulo `N` descends to congruence modulo a divisor `m` of `N`. -/
private theorem redZ_eq_of_dvd {N m : ℕ} (hm : m ∣ N) {σ τ : SL(2, ℤ)}
    (h : redZ N σ = redZ N τ) : redZ m σ = redZ m τ := by
  ext i j
  have h1 := congrArg (fun x : SL(2, ZMod N) => x i j) h
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    eq_intCast] at h1 ⊢
  rw [ZMod.intCast_eq_intCast_iff] at h1 ⊢
  exact h1.of_dvd (by exact_mod_cast hm)

/-- Congruence modulo `p^a` and modulo `M` is congruence modulo `q`. -/
private theorem reductionHom_eq_of_redZ {σ τ : SL(2, ℤ)}
    (hp : redZ (S.p ^ S.a) σ = redZ (S.p ^ S.a) τ) (hM : redZ S.M σ = redZ S.M τ) :
    Hecke.reductionHom g σ = Hecke.reductionHom g τ := by
  ext i j
  have h1 := congrArg (fun x : SL(2, ZMod (S.p ^ S.a)) => x i j) hp
  have h2 := congrArg (fun x : SL(2, ZMod S.M) => x i j) hM
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    eq_intCast] at h1 h2
  simp only [Hecke.reductionHom, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, eq_intCast]
  rw [ZMod.intCast_eq_intCast_iff] at h1 h2 ⊢
  rw [S.hqM]
  push_cast
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using S.coprime_pow_M S.a)).mp ⟨h1, h2⟩

/-- **The cell `b = a`**: `cc g (liftM Y) (p^e n) = [e = a] newformCuspCoeff S Y n` for `p ∤ n`. -/
theorem slashCoeff_cell_top (Y : SL(2, ZMod S.M)) (e : ℕ) {n : ℕ} (hn : ¬ S.p ∣ n) :
    Hecke.slashCoeff g (liftP S 1 * liftM S Y) (S.p ^ e * n) = if e = S.a then newformCuspCoeff S Y
        n else 0 := by
  have h1 : Hecke.reductionHom g (liftP S 1) = Hecke.reductionHom g 1 :=
    reductionHom_eq_of_redZ S (by rw [redZ_liftP, map_one]) (by rw [redZ_liftP_M, map_one])
  have hred : Hecke.reductionHom g (liftP S 1 * liftM S Y) = Hecke.reductionHom g (liftM S Y) := by
    rw [map_mul, h1, map_one, one_mul]
  rw [Hecke.slashCoeff_eq_of_reductionHom_eq g hred, slashCoeff_liftM, spread]
  by_cases he : S.a ≤ e
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
    have hdvd : S.p ^ S.a ∣ S.p ^ (S.a + t) * n := ⟨S.p ^ t * n, by rw [pow_add, mul_assoc]⟩
    rw [ite_eq_left hdvd, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos S.hp.pos _)]
    rcases t with _ | t
    · simp
    · rw [ite_eq_right (by omega), pow_succ, mul_comm (S.p ^ t) S.p, mul_assoc,
                            newformCuspCoeff_prime_mul]
  · have hndvd : ¬ S.p ^ S.a ∣ S.p ^ e * n := by
      intro h
      have hcop : Nat.Coprime (S.p ^ S.a) n :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd S.hp).mpr hn)
      have := (Nat.pow_dvd_pow_iff_le_right S.hp.one_lt).mp (hcop.dvd_of_dvd_mul_right h)
      exact he this
    rw [ite_eq_right hndvd, ite_eq_right (by omega)]

/-- `sLift · liftM Y` at width `q`: `λ p^{-a(k-1)}` times the `M`-cusp data at `conjD (p^a) Y`. -/
private theorem slashCoeff_sLift_liftM (Y : SL(2, ZMod S.M)) :
    Hecke.slashCoeff g (sLift S * liftM S Y) = fun m => (alEig S * (((S.p ^ S.a : ℕ) : ℂ) ^
      ((g.k : ℤ) - 1))⁻¹) * newformCuspCoeff S (Hecke.conjD (primeUnit S ^ S.a) Y) m := by
  set d : ℕ := S.p ^ S.a with hd
  set σ := liftM S Y with hσ
  have hL : S.a ≤ S.L := by unfold Setup.L; omega
  -- `σ ≡ 1 (mod p^L)`, so `p^a` divides `σ₀₁` and `σ₁₁ - 1`
  have hσp := redZ_liftM_p S Y
  have hent : ∀ i j, (((σ i j : ℤ) : ZMod (S.p ^ S.L))) = (1 : SL(2, ZMod (S.p ^ S.L))) i j := by
    intro i j
    have := congrArg (fun x : SL(2, ZMod (S.p ^ S.L)) => x i j) hσp
    simpa [Matrix.SpecialLinearGroup.map_apply_coe] using this
  have hpa : ((S.p : ℤ) ^ S.a) ∣ (S.p : ℤ) ^ S.L := pow_dvd_pow _ hL
  have hB : ((S.p : ℤ) ^ S.a) ∣ σ 0 1 := by
    refine hpa.trans ?_
    have := hent 0 1
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      at this
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have hD : ((S.p : ℤ) ^ S.a) ∣ σ 1 1 - 1 := by
    refine hpa.trans ?_
    have := hent 1 1
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at this
    have h' : (((σ 1 1 - 1 : ℤ) : ZMod (S.p ^ S.L))) = 0 := by push_cast; rw [this]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  obtain ⟨b', hb'⟩ := hB
  -- `σ' = diag(p^a,1)⁻¹ σ diag(p^a,1)`
  obtain ⟨σ', hσ'⟩ : ∃ σ' : SL(2, ℤ), (σ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![σ 0 0, b'; σ 1 0 * (S.p : ℤ) ^ S.a, σ 1 1] := by
    refine ⟨⟨!![σ 0 0, b'; σ 1 0 * (S.p : ℤ) ^ S.a, σ 1 1], ?_⟩, rfl⟩
    have h := σ.2
    rw [Matrix.det_fin_two, hb'] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h
  have he : ∀ i j, σ' i j = !![σ 0 0, b'; σ 1 0 * (S.p : ℤ) ^ S.a, σ 1 1] i j := by
    intro i j; rw [← hσ']
  have hco : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) :=
    fun A i j => rfl
  -- `σ · diag(p^a,1) = diag(p^a,1) · σ'`
  have h1 : (σ : GL (Fin 2) ℝ) * TauCeti.scaleGL d = TauCeti.scaleGL d * (σ' : GL (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_scaleGL,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco, he]
    fin_cases i <;> fin_cases j <;> simp [hb', hd]
    ring
  have hGL : ((sLift S * σ : SL(2, ℤ)) : GL (Fin 2) ℝ) * TauCeti.scaleGL d =
      alGL S S.a * (σ' : GL (Fin 2) ℝ) := by
    rw [alGL, scaleP, mul_assoc, ← h1, ← mul_assoc, map_mul, map_mul]
  -- the slashed relation
  set F := ⇑g.f
  set k : ℤ := (g.k : ℤ)
  have hslash : (F ∣[k] (sLift S * σ)) ∣[k] TauCeti.scaleGL d = alEig S • (F ∣[k] σ') := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hGL, SlashAction.slash_mul, slash_alGL,
      ← ModularForm.SL_slash, ModularForm.SL_smul_slash]
  -- `σ'` is an `M`-cusp lift of `conjD (p^a) Y` at level `p^a M`
  obtain ⟨u, hu_def⟩ : ∃ u : (ZMod S.M)ˣ, u = primeUnit S ^ S.a := ⟨_, rfl⟩
  have hu : (u : ZMod S.M) = (S.p : ZMod S.M) ^ S.a := by
    rw [hu_def, Units.val_pow_eq_pow_val, primeUnit, ZMod.coe_unitOfCoprime]
  have hY := redZ_liftM S Y
  have hlift : IsMLiftAt S S.a (Hecke.conjD (primeUnit S ^ S.a) Y) σ' := by
    rw [← hu_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hY]
      ext i j
      have hm := u.mul_inv
      rw [hu] at hm
      fin_cases i <;> fin_cases j <;> simp [he, hb', hu, ← hσ]
      linear_combination (-(b' : ZMod S.M)) * hm
    · rw [he]; exact ⟨σ 1 0, by simp [mul_comm]⟩
    · rw [he]; simpa using hD
  have h0 : HasQExp (F ∣[k] σ') S.M (newformCuspCoeff S (Hecke.conjD (primeUnit S ^ S.a) Y)) :=
    hasQExp_cuspCoeff S (toNewform g) S.hqM hL hlift
  have h2 := (h0.comp_scale_inv d).const_mul (alEig S * ((d : ℂ) ^ (k - 1))⁻¹)
  have hdk : ((d : ℂ) ^ (k - 1)) ≠ 0 := zpow_ne_zero _ (by simp [hd, S.hp.ne_zero])
  have h3 : HasQExp (F ∣[k] (sLift S * σ)) g.q
      (fun m => (alEig S * ((d : ℂ) ^ (k - 1))⁻¹) * newformCuspCoeff S
          (Hecke.conjD (primeUnit S ^ S.a) Y) m) := by
    have hq : ((d : ℕ) : ℝ) * (S.M : ℝ) = (g.q : ℝ) := by rw [S.hqM, hd]; push_cast; ring
    rw [← hq]
    refine h2.congr_fun (fun τ => ?_)
    have hv := congrFun hslash ((TauCeti.scaleGL d)⁻¹ • τ)
    rw [TauCeti.slash_scaleGL_apply, smul_inv_smul, Pi.smul_apply, smul_eq_mul] at hv
    rw [mul_comm (alEig S), mul_assoc, ← hv, inv_mul_cancel_left₀ hdk]
  funext m
  exact (Hecke.slashCoeff_unique g _ (fun τ => h3 τ) m).symm

/-- **The cell `b = 0`**: the coefficients of `g ∣ (liftP sMat · liftM Y)` at `p^e n` are
`[e = 0] κ newformCuspCoeff S (conjD w Y) n`. -/
theorem exists_slashCoeff_cell_zero : ∃ (κ : ℂ) (w : (ZMod S.M)ˣ), ∀ (Y : SL(2, ZMod S.M))
    (e n : ℕ),
    ¬ S.p ∣ n → Hecke.slashCoeff g (liftP S (sMat _) * liftM S Y) (S.p ^ e * n) =
      if e = 0 then κ * newformCuspCoeff S (Hecke.conjD w Y) n else 0 := by
  refine ⟨alEig S * (((S.p ^ S.a : ℕ) : ℂ) ^ ((g.k : ℤ) - 1))⁻¹, primeUnit S ^ S.a,
    fun Y e n _ => ?_⟩
  have hsZ : ∀ N : ℕ, redZ N (sMat ℤ) = sMat (ZMod N) := by
    intro N; ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · change (Int.castRingHom (ZMod N)) 0 = 0; simp
    · change (Int.castRingHom (ZMod N)) (-1) = -1; simp
    · change (Int.castRingHom (ZMod N)) 1 = 1; simp
    · change (Int.castRingHom (ZMod N)) 0 = 0; simp
  have hL : S.a ≤ S.L := by unfold Setup.L; omega
  have h1 : Hecke.reductionHom g (liftP S (sMat _)) = Hecke.reductionHom g (sLift S) := by
    refine reductionHom_eq_of_redZ S ?_ (by rw [redZ_liftP_M, redZ_sLift_M])
    rw [redZ_liftP, ← hsZ]
    refine (redZ_eq_of_dvd (pow_dvd_pow _ hL) ?_).symm
    rw [redZ_sLift, hsZ]
  have hred : Hecke.reductionHom g (liftP S (sMat _) * liftM S Y) = Hecke.reductionHom g
      (sLift S * liftM S Y) := by
    rw [map_mul, map_mul, h1]
  rw [Hecke.slashCoeff_eq_of_reductionHom_eq g hred, slashCoeff_sLift_liftM]
  rcases e with _ | e
  · simp
  · rw [ite_eq_right (by omega), pow_succ, mul_comm (S.p ^ e) S.p, mul_assoc]
    simp only [newformCuspCoeff_prime_mul, mul_zero]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
