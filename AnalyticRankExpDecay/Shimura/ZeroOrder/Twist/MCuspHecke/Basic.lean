module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCusp

import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCuspHecke.Slash
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Infinity -- shake: keep

/-!
# The Hecke relations at the `M`-cusps

Let `F` be a newform of level `p^c M`, `Z ∈ SL₂(ℤ/M)` and `p ∤ n`. Then

`cuspCoeff S F Z (p^i n) = a_F(p^i) · cuspCoeff S F (conjD (p^{-i}) Z) n`.

For `c ≥ 1`, `U_p F = a_F(p) F` slashed by a lift `σ ≡ 1 (mod p^{c+1})` of `Z` gives
`a(p) D(Z, m) = D(conjD p Z, p m)`, as `Local.Exact.up_slashCoeff` does for `q = p M`; induct, with
`a(p^i) = a(p)^i`. For `c = 0` the nebentypus is trivial and `T_p` has the extra term `diag(p, 1)`,
as in `Hecke.slashCoeffMod_hecke`; the recursion `a(p^{i+1}) = a(p) a(p^i) - p^{k-1} a(p^{i-1})`
closes the induction. For `g` itself (`a ≥ 2`, so `a_g(p) = 0`) the data vanish at multiples of `p`.

## Main results

* `cuspCoeff_prime_pow_mul`: the formula above.
* `newformCuspCoeff_prime_mul`: `newformCuspCoeff S Y (p m) = 0`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

open Hecke in
private theorem sum_qParam_W_αFin (W : ℕ) (hW : W ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ) (τ : ℍ) (n : ℕ) :
    ∑ j ∈ Finset.range ℓ, Function.Periodic.qParam (W : ℝ) ((αFin W ℓ hℓ j • τ : ℍ) : ℂ) ^ n =
      if ℓ ∣ n then (ℓ : ℂ) * Function.Periodic.qParam (W : ℝ) τ ^ (n / ℓ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hq0 : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  have hterm : ∀ j ∈ Finset.range ℓ,
      Function.Periodic.qParam (W : ℝ) ((αFin W ℓ hℓ j • τ : ℍ) : ℂ) ^ n =
        cexp (2 * Real.pi * Complex.I * n * τ / (W * ℓ)) *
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

open Hecke in
private theorem qParam_W_αInf (W : ℕ) (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : ℍ) :
    Function.Periodic.qParam (W : ℝ) ((αInf ℓ hℓ • τ : ℍ) : ℂ) =
      Function.Periodic.qParam (W : ℝ) τ ^ ℓ := by
  rw [coe_αInf_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; ring

open Hecke MCuspHecke in
/-- **The Hecke relation at the `M`-cusps**:
`a(p) D(Z, m) = D(conjD p Z, p m) + ε p^{k-1} [p ∣ m] D(conjD p⁻¹ Z, m / p)`. -/
private theorem hecke_cuspCoeff {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) (m : ℕ) :
    (qExpansion 1 F.toCuspForm).coeff S.p * cuspCoeff S F Z m =
      cuspCoeff S F (conjD (primeUnit S) Z) (S.p * m) + nebentypusValue F S.p * (S.p : ℂ) ^
          (k - 1) *
        (if S.p ∣ m then cuspCoeff S F (conjD (primeUnit S)⁻¹ Z) (m / S.p) else 0) := by
  have hp := S.hp
  have hℓ0 : 0 < S.p := hp.pos
  have hM0 : S.M ≠ 0 := NeZero.ne S.M
  set σ := liftM S Z with hσdef
  have hσM : redZ S.M σ = Z := redZ_liftM S Z
  have hL : 1 ≤ S.L := by unfold Setup.L; have := S.ha; omega
  have hdvdL : ∀ i j : Fin 2, ((S.p : ℤ) ^ S.L) ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro i j
    have := dvd_sub_one_of_redZ (redZ_liftM_p S Z) i j
    exact_mod_cast this
  have hdvd : ∀ i j : Fin 2, (S.p : ℤ) ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    fun i j => dvd_trans (dvd_pow_self _ (by omega)) (hdvdL i j)
  have hc10 : (S.p : ℤ) ^ c ∣ σ 1 0 := by
    have := hdvdL 1 0
    simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at this
    exact dvd_trans (pow_dvd_pow _ hc) this
  have hc11 : (S.p : ℤ) ^ c ∣ σ 1 1 - 1 := by
    have := hdvdL 1 1
    simp only [Matrix.one_apply_eq] at this
    exact dvd_trans (pow_dvd_pow _ hc) this
  obtain ⟨b', hb'⟩ : (S.p : ℤ) ∣ σ 0 1 := by simpa using hdvd 0 1
  obtain ⟨c', hc'⟩ : (S.p : ℤ) ∣ σ 1 0 := by simpa using hdvd 1 0
  obtain ⟨e, he⟩ : (S.p : ℤ) ∣ σ 1 1 - σ 0 0 := by
    have h1 := hdvd 0 0; have h2 := hdvd 1 1
    simp only [Fin.isValue, one_apply_eq] at h1 h2
    have := dvd_sub h2 h1
    simpa using this
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rwa [Matrix.det_fin_two] at this
  -- the matrices `γ_∞`, `γ_j`
  let γI : SL(2, ℤ) := ⟨!![σ 0 0, S.p * σ 0 1; c', σ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdetσ; linear_combination hdetσ⟩
  let γF : ℕ → SL(2, ℤ) := fun j => ⟨!![σ 0 0 + S.M * j * σ 1 0,
    b' + S.M * j * e - S.M ^ 2 * j ^ 2 * c'; S.p * σ 1 0, σ 1 1 - S.M * j * σ 1 0], by
    rw [Matrix.det_fin_two_of]
    have he' : σ 1 1 = σ 0 0 + S.p * e := by linear_combination he
    rw [hb', hc', he'] at hdetσ
    rw [hc', he']
    linear_combination hdetσ⟩
  -- the matrix identities in `GL₂(ℝ)`
  have hco : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) := fun A i j => rfl
  have hI : αInf S.p hℓ0 * (σ : GL (Fin 2) ℝ) = (γI : GL (Fin 2) ℝ) * αInf S.p hℓ0 := by
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco]
    fin_cases i <;> fin_cases j <;>
      simp [αInf, γI, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        hc'] <;> ring
  have hF' : ∀ j, αFin S.M S.p hℓ0 j * (σ : GL (Fin 2) ℝ) =
      (γF j : GL (Fin 2) ℝ) * αFin S.M S.p hℓ0 j := by
    intro j
    have he' : (σ 1 1 : ℝ) = σ 0 0 + S.p * e := by
      exact_mod_cast (by linear_combination he : σ 1 1 = σ 0 0 + S.p * e)
    have hb'' : (σ 0 1 : ℝ) = S.p * b' := by exact_mod_cast hb'
    have hc'' : (σ 1 0 : ℝ) = S.p * c' := by exact_mod_cast hc'
    ext i k
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco]
    fin_cases i <;> fin_cases k <;>
      simp [αFin, γF, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        ] <;>
      simp only [he', hb'', hc''] <;> ring
  -- reductions modulo `M`
  set u := primeUnit S with hu
  have huℓ : (u : ZMod S.M) = S.p := ZMod.coe_unitOfCoprime _ _
  have huinv : ((u⁻¹ : (ZMod S.M)ˣ) : ZMod S.M) * S.p = 1 := by rw [← huℓ]; exact u.inv_mul
  have hx : ∀ i j, Z i j = ((σ i j : ℤ) : ZMod S.M) := by
    intro i j; rw [← hσM]; rfl
  set v : ZMod S.M := ((u⁻¹ : (ZMod S.M)ˣ) : ZMod S.M) with hv
  have hbq : ((σ 0 1 : ℤ) : ZMod S.M) = S.p * b' := by rw [hb']; push_cast; ring
  have hcq : ((σ 1 0 : ℤ) : ZMod S.M) = S.p * c' := by rw [hc']; push_cast; ring
  have hred_apply : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      (redZ S.M A) i j = ((A i j : ℤ) : ZMod S.M) := fun _ _ _ => rfl
  have hredF : ∀ j, redZ S.M (γF j) = conjD u Z := by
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
      | (linear_combination (-(b' : ZMod S.M)) * huinv - v * hbq)
  have hredI : redZ S.M γI = conjD u⁻¹ Z := by
    ext i k
    rw [hred_apply]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, Int.cast_mul, Int.cast_natCast, conjD_apply, hx, inv_inv,
          huℓ, γI] <;>
      first
      | ring1
      | (linear_combination (-(c' : ZMod S.M)) * huinv - v * hcq)
  -- the lifts
  have hσlift : IsMLiftAt S c Z σ := IsMLift.isMLiftAt S (isMLift_liftM S Z) hc
  have hFlift : ∀ j, IsMLiftAt S c (conjD u Z) (γF j) := by
    intro j
    refine ⟨hredF j, ?_, ?_⟩
    · change (S.p : ℤ) ^ c ∣ S.p * σ 1 0
      exact dvd_mul_of_dvd_right hc10 _
    · change (S.p : ℤ) ^ c ∣ σ 1 1 - S.M * j * σ 1 0 - 1
      have := dvd_sub hc11 (dvd_mul_of_dvd_right hc10 ((S.M : ℤ) * j))
      convert this using 1; ring
  -- the slashed Hecke relation
  set Fn := ⇑F.toCuspForm
  set a := (qExpansion 1 F.toCuspForm).coeff S.p with ha
  set ε := nebentypusValue F S.p with hε
  have hslash : a • (Fn ∣[k] σ) = ε • ((Fn ∣[k] γI) ∣[k] αInf S.p hℓ0) +
      ∑ j ∈ Finset.range S.p, (Fn ∣[k] γF j) ∣[k] αFin S.M S.p hℓ0 j := by
    have h := congrArg (fun G => G ∣[k] σ) (hecke_slash F hp (M := S.M) S.hpM)
    simp only [ModularForm.SL_smul_slash, SlashAction.add_slash, SlashAction.sum_slash] at h
    rw [h]
    congr 1
    · rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hI, SlashAction.slash_mul,
        ← ModularForm.SL_slash]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hF' j, SlashAction.slash_mul,
        ← ModularForm.SL_slash]
  -- compare expansions
  have hinj : Function.Injective (fun m : ℕ => S.p * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hℓ0 h
  have hℓC : (S.p : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have key : HasQExp (fun τ => a * (Fn ∣[k] σ) τ) S.M (fun m =>
      cuspCoeff S F (conjD u Z) (S.p * m) + ε * (S.p : ℂ) ^ (k - 1) *
        (if S.p ∣ m then cuspCoeff S F (conjD u⁻¹ Z) (m / S.p) else 0)) := by
    intro τ
    set Q := Function.Periodic.qParam (S.M : ℝ) (τ : ℂ)
    have HI : HasSum (fun m => ε * (S.p : ℂ) ^ (k - 1) *
        (if S.p ∣ m then cuspCoeff S F (conjD u⁻¹ Z) (m / S.p) else 0) * Q ^ m)
        (ε * ((S.p : ℂ) ^ (k - 1) * (Fn ∣[k] γI) (αInf S.p hℓ0 • τ))) := by
      by_cases hc0 : c = 0
      · have hIlift : IsMLiftAt S c (conjD u⁻¹ Z) γI := ⟨hredI, by simp [hc0], by simp [hc0]⟩
        have h := hasQExp_cuspCoeff S F hN hc hIlift (αInf S.p hℓ0 • τ)
        rw [qParam_W_αInf] at h
        have h' : HasSum (fun m => (if S.p ∣ m then cuspCoeff S F (conjD u⁻¹ Z) (m / S.p) else 0) *
            Q ^ m) ((Fn ∣[k] γI) (αInf S.p hℓ0 • τ)) := by
          rw [← hinj.hasSum_iff]
          · convert h using 1
            funext m
            simp only [Function.comp_apply, dvd_mul_right, ite_true,
              Nat.mul_div_cancel_left _ hℓ0]
            rw [← pow_mul, mul_comm S.p m]
          · intro y hy
            have : ¬ S.p ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
            simp [this]
        convert h'.mul_left (ε * (S.p : ℂ) ^ (k - 1)) using 1
        · funext m; ring
        · ring
      · have hε0 : ε = 0 := nebentypusValue_eq_zero F hp (by
          rw [hN]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hc0) _)
        simp only [hε0, zero_mul]
        exact hasSum_zero
    have HF : HasSum (fun m => (S.p : ℂ) * cuspCoeff S F (conjD u Z) (S.p * m) * Q ^ m)
        (∑ j ∈ Finset.range S.p, (Fn ∣[k] γF j) (αFin S.M S.p hℓ0 j • τ)) := by
      have h := hasSum_sum (s := Finset.range S.p)
        (fun j _ => hasQExp_cuspCoeff S F hN hc (hFlift j) (αFin S.M S.p hℓ0 j • τ))
      simp only [← Finset.mul_sum, sum_qParam_W_αFin S.M hM0 hℓ0 τ] at h
      rw [← hinj.hasSum_iff] at h
      · convert h using 1
        funext m
        simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hℓ0]
        ring
      · intro y hy
        have : ¬ S.p ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
        simp [this]
    have H := HI.add (HF.mul_left (S.p : ℂ)⁻¹)
    have hval := congrFun hslash τ
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, slash_αInf_apply,
      slash_αFin_apply] at hval
    change HasSum _ (a * (Fn ∣[k] σ) τ)
    rw [hval, ← Finset.mul_sum]
    convert H using 1
    funext m
    field_simp
    ring
  have h1 : HasQExp (fun τ => a * (Fn ∣[k] σ) τ) S.M (fun m => a * cuspCoeff S F Z m) :=
    (hasQExp_cuspCoeff S F hN hc hσlift).const_mul a
  have hM : (0 : ℝ) < S.M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  exact congrFun (HasQExp.unique hM h1 key) m

/-- **The Hecke relation at the `M`-cusps**:
`cuspCoeff S F Z (p^i n) = a_F(p^i) · cuspCoeff S F (conjD (p^{-i}) Z) n` for `p ∤ n`. -/
theorem cuspCoeff_prime_pow_mul {N c : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hc : c ≤ S.L) (Z : SL(2, ZMod S.M)) (i : ℕ)
    {n : ℕ} (hn : ¬ S.p ∣ n) :
    cuspCoeff S F Z (S.p ^ i * n) = (qExpansion 1 F.toCuspForm).coeff (S.p ^ i) *
      cuspCoeff S F (Hecke.conjD ((primeUnit S) ^ (-(i : ℤ))) Z) n := by
  have hp := S.hp
  set u := primeUnit S with hu
  set A : ℕ → ℂ := fun n => (qExpansion 1 F.toCuspForm).coeff n with hA
  set ε := MCuspHecke.nebentypusValue F S.p with hε
  -- `D(Z, p m)` in terms of `D(·, m)` and `D(·, m / p)`
  have hrec : ∀ (Z : SL(2, ZMod S.M)) (m : ℕ), cuspCoeff S F Z (S.p * m) =
      A S.p * cuspCoeff S F (Hecke.conjD u⁻¹ Z) m - ε * (S.p : ℂ) ^ (k - 1) *
        (if S.p ∣ m then cuspCoeff S F (Hecke.conjD u⁻¹ (Hecke.conjD u⁻¹ Z)) (m / S.p) else 0) := by
    intro Z m
    have h := hecke_cuspCoeff S F hN hc (Hecke.conjD u⁻¹ Z) m
    rw [Hecke.conjD_conjD, mul_inv_cancel, Hecke.conjD_one] at h
    linear_combination -h
  have hconj : ∀ (j : ℕ) (Z : SL(2, ZMod S.M)),
      Hecke.conjD (u ^ (-(j : ℤ))) (Hecke.conjD u⁻¹ Z) =
        Hecke.conjD (u ^ (-((j + 1 : ℕ) : ℤ))) Z := by
    intro j Z
    rw [Hecke.conjD_conjD]
    congr 1
    push_cast
    group
  have hA1 : A 1 = 1 := F.isNorm
  have hdiv : ∀ j : ℕ, S.p ^ (j + 1) * n / S.p = S.p ^ j * n := by
    intro j
    rw [pow_succ, mul_comm (S.p ^ j) S.p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hApow : ∀ j : ℕ, A (S.p ^ (j + 2)) =
      A S.p * A (S.p ^ (j + 1)) - ε * (S.p : ℂ) ^ (k - 1) * A (S.p ^ j) := by
    intro j
    have h := MCuspHecke.coeff_prime_mul F hp (S.p ^ (j + 1))
    rw [ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero j)), pow_succ S.p j,
      Nat.mul_div_cancel _ hp.pos, ← pow_succ, ← pow_succ'] at h
    exact h
  have key : ∀ j : ℕ,
      (∀ Z, cuspCoeff S F Z (S.p ^ j * n) = A (S.p ^ j) * cuspCoeff S F
          (Hecke.conjD (u ^ (-(j : ℤ))) Z) n) ∧
      (∀ Z, cuspCoeff S F Z (S.p ^ (j + 1) * n) =
        A (S.p ^ (j + 1)) * cuspCoeff S F (Hecke.conjD (u ^ (-((j + 1 : ℕ) : ℤ))) Z) n) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun Z => by simp [hA1, Hecke.conjD_one], fun Z => ?_⟩
      rw [pow_one, hrec, ite_eq_right hn, mul_zero, sub_zero]
      simp
    | succ j ih =>
      refine ⟨ih.2, fun Z => ?_⟩
      rw [show S.p ^ (j + 1 + 1) * n = S.p * (S.p ^ (j + 1) * n) by ring, hrec,
        ite_eq_left (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _), hdiv, ih.2, ih.1,
        hconj j, hconj (j + 1), hApow]
      ring
  exact (key i).1 Z

/-- The `M`-cusp data of `g` vanish at multiples of `p` (`a_g(p) = 0`, as `p² ∣ q`). -/
theorem newformCuspCoeff_prime_mul (Y : SL(2, ZMod S.M)) (m : ℕ) : newformCuspCoeff S Y (S.p * m) =
    0 := by
  have hN : g.q = S.p ^ S.a * S.M := S.hqM
  have hc : S.a ≤ S.L := by unfold Setup.L; omega
  by_cases hm : m = 0
  · subst hm
    rw [mul_zero]
    exact cuspCoeff_zero S (toNewform g) hN hc Y
  obtain ⟨j, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm S.p S.hp.ne_one
  rw [← mul_assoc, ← pow_succ', newformCuspCoeff,
    cuspCoeff_prime_pow_mul S (toNewform g) hN hc Y (j + 1) hn]
  have hb : 2 ≤ g.q.factorization S.p := by
    rw [S.hqM, Nat.factorization_mul (pow_ne_zero _ S.hp.ne_zero) (NeZero.ne S.M),
      Finsupp.add_apply, S.hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd S.hpM]
    have := S.ha
    omega
  have ha0 : (qExpansion 1 (toNewform g).toCuspForm).coeff S.p = 0 := by
    rw [qExpansion_toNewform]
    exact coeff_prime_eq_zero_of_two_le_factorization g S.hp hb
  have hpow : (qExpansion 1 (toNewform g).toCuspForm).coeff (S.p ^ (j + 1)) = 0 := by
    rw [pow_succ', MCuspHecke.coeff_prime_mul _ S.hp, ha0, zero_mul,
      MCuspHecke.nebentypusValue_eq_zero _ S.hp ⟨S.p ^ (S.a - 1) * S.M, by
        rw [hN, ← mul_assoc, ← pow_succ']; congr 2; have := S.ha; omega⟩]
    simp
  rw [hpow, zero_mul]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
