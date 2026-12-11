module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistSpan

/-!
# Twisting by a `p`-power character commutes with the `M`-cusps

For `ψ` modulo `p^j` with `j < a`, `Z ∈ SL₂(ℤ/M)` and `p ∤ m`:

`cuspCoeff S (twistNewform S ψ) Z m = ψ(M)⁻¹ ψ(m) · newformCuspCoeff S Z m`.

For `f : ℤ/p^J → ℂ` (`J = j + 1`) and a `1`-periodic `F`, let
`trSum F f = ∑_v f̂(v) F(· + v/p^J)`. At width `1` it has coefficients `f(n) a_F(n)`; at an
`M`-cusp `σ`, conjugating `σ` by the translations `v/p^J` gives an integral `M`-lift of the same
class, and `trSum F f ∣ σ` has width-`M` coefficients `f(n M⁻¹) cuspCoeff(Z, n)`. The coefficients
of `twistNewform S ψ` prime to `p` are `ψ(n) a_g(n)`, so the `trSum`s of `twistNewform S ψ` with
`f = [unit]` and of `g` with `f = ψ · [unit]` agree at width `1`, hence everywhere; comparing their
width-`M` coefficients gives the formula. The bound `j < a` keeps every level met (`p^c M`,
`c ≤ a + 2j`) and every conjugation inside the working exponent `L = 6a`.

## Main results

* `cuspCoeff_twistNewform`: the formula above.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-! ### Finite Fourier analysis on `ℤ/Nf` -/

section Fourier

variable {Nf : ℕ} [NeZero Nf]

/-- Fourier coefficients of `f`, normalized so that `f x = ∑ v, fc f v · e(v x / Nf)`. -/
private def fc (f : ZMod Nf → ℂ) (v : ZMod Nf) : ℂ := (Nf : ℂ)⁻¹ * ZMod.dft f v

private theorem sum_fc_mul (f : ZMod Nf → ℂ) (x : ZMod Nf) :
    ∑ v, fc f v * ZMod.stdAddChar (v * x) = f x := by
  have h := congrFun (LinearEquiv.symm_apply_apply (ZMod.dft (N := Nf) (E := ℂ)) f) x
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [fc, smul_eq_mul]
  ring

private theorem cexp_eq_stdAddChar (z : ℤ) :
    cexp (2 * Real.pi * Complex.I * z / Nf) = ZMod.stdAddChar (z : ZMod Nf) :=
  (ZMod.stdAddChar_coe z).symm

/-- `∑_v fc f v · F(τ + v/Nf)`. -/
private def trSum (F : ℍ → ℂ) (f : ZMod Nf → ℂ) (τ : ℍ) : ℂ :=
  ∑ v : ZMod Nf, fc f v * F ((((v.val : ℕ) : ℝ) / (Nf : ℝ)) +ᵥ τ)

private theorem hasQExp_trSum {F : ℍ → ℂ} {a : ℕ → ℂ} (h : HasQExp F 1 a) (f : ZMod Nf → ℂ) :
    HasQExp (trSum F f) 1 (fun n => f n * a n) := by
  have H := HasQExp.sum (Finset.univ : Finset (ZMod Nf))
    (fun v _ => (h.translate ((((v.val : ℕ) : ℝ) / (Nf : ℝ)))).const_mul (fc f v))
  refine H.congr_coeff <| funext fun n => ?_
  have he : ∀ v : ZMod Nf,
      cexp (2 * Real.pi * Complex.I * n * ((((v.val : ℕ) : ℝ) / (Nf : ℝ) : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ)) = ZMod.stdAddChar (v * (n : ZMod Nf)) := by
    intro v
    have := cexp_eq_stdAddChar (Nf := Nf) ((v.val * n : ℕ) : ℤ)
    rw [show (((v.val * n : ℕ) : ℤ) : ZMod Nf) = v * n by
      push_cast [ZMod.natCast_zmod_val]; rfl] at this
    rw [← this]
    congr 1
    push_cast
    ring
  rw [← sum_fc_mul f n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [he]
  ring

/-- A width-`1` expansion makes `F` invariant under integer translations. -/
private theorem HasQExp.periodic_int {F : ℍ → ℂ} {a : ℕ → ℂ} (h : HasQExp F 1 a) (w : ℤ)
    (τ : ℍ) : F ((w : ℝ) +ᵥ τ) = F τ := by
  have h1 := h.translate (w : ℝ) τ
  beta_reduce at h1
  have h2 : (fun n : ℕ => a n * cexp (2 * Real.pi * Complex.I * n * ((w : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) *
      Function.Periodic.qParam 1 τ ^ n) = fun n => a n * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    rw [show cexp (2 * Real.pi * Complex.I * n * ((w : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) = 1 from
      Complex.exp_eq_one_iff.mpr ⟨n * w, by push_cast; ring⟩, mul_one]
  rw [h2] at h1
  exact h1.unique (h τ)

end Fourier

/-! ### Conjugating a cusp lift by a translation -/

/-- For `σ ≡ 1 (mod p^L)` and `s = M y / p^J` (`2J ≤ L`), `U_s σ U_s⁻¹` is an integral matrix
`≡ σ (mod M)` with the same bottom-left entry, `≡ 1 (mod p^{L-J})` at the bottom right, and
`σ • τ + s = σ' • (τ + s)` with the same denominator. -/
private theorem exists_conj {σ : SL(2, ℤ)} (hσ : redZ (S.p ^ S.L) σ = 1) {J : ℕ}
    (hJ : 2 * J ≤ S.L) (y : ℤ) :
    ∃ σ' : SL(2, ℤ), redZ S.M σ' = redZ S.M σ ∧ σ' 1 0 = σ 1 0 ∧
      ((S.p : ℤ) ^ (S.L - J) ∣ σ' 1 1 - 1) ∧ ∀ τ : ℍ,
        (((S.M : ℝ) * (y : ℝ) / (S.p : ℝ) ^ J) +ᵥ (σ • τ) =
          σ' • (((S.M : ℝ) * (y : ℝ) / (S.p : ℝ) ^ J) +ᵥ τ)) ∧
        denom σ' (((S.M : ℝ) * (y : ℝ) / (S.p : ℝ) ^ J) +ᵥ τ) = denom σ τ := by
  have hd := dvd_sub_one_of_redZ hσ
  have h10 : (S.p : ℤ) ^ S.L ∣ σ 1 0 := by simpa using hd 1 0
  have h00 : (S.p : ℤ) ^ S.L ∣ σ 0 0 - 1 := by simpa using hd 0 0
  have h11 : (S.p : ℤ) ^ S.L ∣ σ 1 1 - 1 := by simpa using hd 1 1
  set P : ℤ := (S.p : ℤ) ^ J with hPdef
  obtain ⟨γ, hγ⟩ := h10
  obtain ⟨β, hβ⟩ : P ∣ σ 1 1 - σ 0 0 := by
    have := dvd_sub h11 h00
    rw [show σ 1 1 - 1 - (σ 0 0 - 1) = σ 1 1 - σ 0 0 by ring] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  set m : ℤ := S.M * y with hm
  set α : ℤ := (S.p : ℤ) ^ (S.L - 2 * J) * γ with hαdef
  have hα : σ 1 0 = P * P * α := by
    rw [hγ, hαdef, hPdef, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  have h11' : σ 1 1 = σ 0 0 + P * β := by linear_combination hβ
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rwa [Matrix.det_fin_two] at this
  obtain ⟨σ', e00, e01, e10, e11⟩ : ∃ σ' : SL(2, ℤ), σ' 0 0 = σ 0 0 + m * α * P ∧
      σ' 0 1 = σ 0 1 + m * β - m ^ 2 * α ∧ σ' 1 0 = σ 1 0 ∧ σ' 1 1 = σ 1 1 - m * α * P := by
    refine ⟨⟨!![σ 0 0 + m * α * P, σ 0 1 + m * β - m ^ 2 * α; σ 1 0, σ 1 1 - m * α * P], ?_⟩,
      rfl, rfl, rfl, rfl⟩
    rw [Matrix.det_fin_two_of]
    rw [hα, h11'] at hdet ⊢
    linear_combination hdet
  refine ⟨σ', ?_, e10, ?_, fun τ => ?_⟩
  · ext i j
    have hM0 : ((S.M : ℤ) : ZMod S.M) = 0 := by simp
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, eq_intCast, Fin.zero_eta, Fin.mk_one, e00, e01, e10, e11, hm] <;>
      push_cast <;> simp
  · rw [e11, show σ 1 1 - m * α * P - 1 = (σ 1 1 - 1) - (S.p : ℤ) ^ (S.L - J) * (m * γ) by
      rw [hαdef, hPdef]
      have : (S.p : ℤ) ^ (S.L - 2 * J) * (S.p : ℤ) ^ J = (S.p : ℤ) ^ (S.L - J) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (-(m * γ)) * this]
    exact dvd_sub ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h11) (dvd_mul_right _ _)
  · have hp0 : (S.p : ℂ) ≠ 0 := by exact_mod_cast S.hp.ne_zero
    have hP0 : (P : ℂ) ≠ 0 := by rw [hPdef]; push_cast; exact pow_ne_zero _ hp0
    set s : ℂ := (m : ℂ) / (P : ℂ) with hs
    have hsr : ((((S.M : ℝ) * (y : ℝ) / (S.p : ℝ) ^ J : ℝ)) : ℂ) = s := by
      rw [hs, hm, hPdef]; push_cast; ring
    have c00 : ((σ' 0 0 : ℤ) : ℂ) = σ 0 0 + s * σ 1 0 := by
      rw [e00, hα, hs]; push_cast; field_simp
    have c01 : ((σ' 0 1 : ℤ) : ℂ) = σ 0 1 + s * (σ 1 1 - σ 0 0) - s ^ 2 * σ 1 0 := by
      rw [e01, hα, h11', hs]; push_cast; field_simp; ring
    have c10 : ((σ' 1 0 : ℤ) : ℂ) = σ 1 0 := by rw [e10]
    have c11 : ((σ' 1 1 : ℤ) : ℂ) = σ 1 1 - s * σ 1 0 := by
      rw [e11, hα, hs]; push_cast; field_simp
    have hden : ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (σ : GL (Fin 2) ℝ) τ
      rwa [ModularGroup.denom_apply] at this
    have hden' : ((σ' 1 0 : ℤ) : ℂ) * (s + (τ : ℂ)) + ((σ' 1 1 : ℤ) : ℂ) =
        ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) := by
      rw [c10, c11]; ring
    constructor
    · apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_specialLinearGroup_apply,
        algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
      rw [hsr, hden', c00, c01, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
      ring
    · rw [ModularGroup.denom_apply, ModularGroup.denom_apply, UpperHalfPlane.coe_vadd, hsr,
        hden']

/-! ### The translated sum at the `M`-cusps -/

private theorem hasQExp_trSum_slash {N c J : ℕ} [NeZero N] {k : ℤ} (F : Newform N k)
    (hN : N = S.p ^ c * S.M) (hcJ : c + 2 * J ≤ S.L)
    {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)} (hσ : IsMLift S Z σ) (f : ZMod (S.p ^ J) → ℂ) :
    HasQExp (fun τ => trSum (⇑F.toCuspForm) f (σ • τ) * denom σ τ ^ (-k)) S.M
      (fun n => cuspCoeff S F Z n * f ((n : ZMod (S.p ^ J)) * (S.M : ZMod (S.p ^ J))⁻¹)) := by
  have hF1 : HasQExp (⇑F.toCuspForm) 1 (fun n => (qExpansion 1 F.toCuspForm).coeff n) :=
    fun τ => ModularForm.hasSum_qExpansion (f := F.toCuspForm) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) τ
  set Mi : ZMod (S.p ^ J) := (S.M : ZMod (S.p ^ J))⁻¹ with hMidef
  have hMi : (S.M : ZMod (S.p ^ J)) * Mi = 1 :=
    ZMod.coe_mul_inv_eq_one _ (S.coprime_pow_M J).symm
  set y : ZMod (S.p ^ J) → ℤ := fun v => ((v * Mi).val : ℤ) with hydef
  have hy : ∀ v : ZMod (S.p ^ J), ∃ w : ℤ, (((v.val : ℕ) : ℝ) / ((S.p ^ J : ℕ) : ℝ)) =
      (w : ℝ) + (S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J := by
    intro v
    obtain ⟨w, hw⟩ : ((S.p ^ J : ℕ) : ℤ) ∣ (v.val : ℤ) - S.M * y v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [hydef, ZMod.natCast_zmod_val]
      rw [← mul_assoc, mul_comm (S.M : ZMod (S.p ^ J)) v, mul_assoc, hMi]
      ring
    refine ⟨w, ?_⟩
    have hp0 : (S.p : ℝ) ^ J ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.hp.ne_zero)
    have hw' : ((v.val : ℕ) : ℝ) = (S.p : ℝ) ^ J * w + (S.M : ℝ) * (y v : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hw
      push_cast at this
      linear_combination this
    rw [hw']
    push_cast
    field_simp
  choose w hw using hy
  have hσ10 : (S.p : ℤ) ^ S.L ∣ σ 1 0 := by simpa using dvd_sub_one_of_redZ hσ.2 1 0
  have hconj : ∀ v : ZMod (S.p ^ J), ∃ σ' : SL(2, ℤ), IsMLiftAt S c Z σ' ∧ ∀ τ : ℍ,
      (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J) +ᵥ (σ • τ) =
        σ' • (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J) +ᵥ τ)) ∧
      denom σ' (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J) +ᵥ τ) = denom σ τ := by
    intro v
    obtain ⟨σ', hM, h10, h11, hτ⟩ := exists_conj S hσ.2 (J := J) (by omega) (y v)
    refine ⟨σ', ⟨hM.trans hσ.1, ?_, ?_⟩, hτ⟩
    · rw [h10]; exact (pow_dvd_pow _ (by omega)).trans hσ10
    · exact (pow_dvd_pow _ (by omega)).trans h11
  choose σ' hσ'M hσ'τ using hconj
  have hterm : ∀ v : ZMod (S.p ^ J), HasQExp
      (fun τ => fc f v * (⇑F.toCuspForm ∣[k] σ' v)
        (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J) +ᵥ τ)) S.M
      (fun n => fc f v * (cuspCoeff S F Z n * cexp (2 * Real.pi * Complex.I * n *
        (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J : ℝ) : ℂ) / ((S.M : ℝ) : ℂ)))) := fun v =>
    ((hasQExp_cuspCoeff S F hN (by omega) (hσ'M v)).translate _).const_mul (fc f v)
  have H := HasQExp.sum (Finset.univ : Finset (ZMod (S.p ^ J))) fun v _ => hterm v
  have hM0 : (S.M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne S.M
  refine (H.congr_fun fun τ => ?_).congr_coeff <| funext fun n => ?_
  · simp only [trSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ModularForm.SL_slash_apply, hw v, add_vadd, hF1.periodic_int, (hσ'τ v τ).1,
      (hσ'τ v τ).2]
    ring
  · rw [← sum_fc_mul f ((n : ZMod (S.p ^ J)) * Mi), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have he : cexp (2 * Real.pi * Complex.I * n *
        (((S.M : ℝ) * (y v : ℝ) / (S.p : ℝ) ^ J : ℝ) : ℂ) / ((S.M : ℝ) : ℂ)) =
        ZMod.stdAddChar (v * ((n : ZMod (S.p ^ J)) * Mi)) := by
      have := cexp_eq_stdAddChar (Nf := S.p ^ J) ((n : ℤ) * y v)
      rw [show (((n : ℤ) * y v : ℤ) : ZMod (S.p ^ J)) = v * ((n : ZMod (S.p ^ J)) * Mi) by
        push_cast [hydef, ZMod.natCast_zmod_val]; ring] at this
      rw [← this]
      congr 1
      push_cast
      field_simp
    rw [he]
    ring

/-! ### The coefficients of the primitive twist away from `p` -/

private theorem coeff_twistNewform {j : ℕ} (ψ : DirichletCharacter ℂ (S.p ^ j)) {n : ℕ}
    (hn : ¬ S.p ∣ n) :
    (qExpansion 1 (twistNewform S ψ).toCuspForm).coeff n = ψ n * (qExpansion 1 ⇑g.f).coeff n := by
  obtain ⟨T, e, he0, -, hsum⟩ := twistG_eq_sum S ψ
  have h1 : HasQExp (⇑(twistG S ψ)) 1 (fun n => ψ n * (qExpansion 1 ⇑g.f).coeff n) := by
    intro τ
    have := ModularForm.hasSum_qExpansion (f := twistG S ψ) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
    simpa only [qExpansion_twistG] using this
  have hG : HasQExp (⇑(twistNewform S ψ).toCuspForm) 1
      (fun n => (qExpansion 1 (twistNewform S ψ).toCuspForm).coeff n) :=
    fun τ => ModularForm.hasSum_qExpansion (f := (twistNewform S ψ).toCuspForm) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
  have h2 : HasQExp
      (fun τ => ∑ t ∈ Finset.range (T + 1), e t * (twistNewform S ψ).toCuspForm (scaleP S t • τ)) 1
      (fun n => ∑ t ∈ Finset.range (T + 1), e t *
        spread (S.p ^ t) (fun n => (qExpansion 1 (twistNewform S ψ).toCuspForm).coeff n) n) :=
    HasQExp.sum _ fun t _ => (hG.comp_scale (S.p ^ t)).const_mul (e t)
  have h3 := HasQExp.unique one_pos h1 (h2.congr_fun fun τ => (hsum τ).symm)
  have h4 := congrFun h3 n
  rw [h4, Finset.sum_eq_single 0]
  · simp [spread, he0]
  · intro t _ ht
    have : ¬ S.p ^ t ∣ n := fun h =>
      hn ((dvd_pow_self S.p ht).trans h)
    simp [spread, this]
  · simp

/-! ### The main result -/

/-- **Twisting commutes with the `M`-cusps** (for `j < a`):
`D_{G_ψ}(Z, m) = ψ(M)⁻¹ ψ(m) newformCuspCoeff Z m` at `p ∤ m`. -/
theorem cuspCoeff_twistNewform {j : ℕ} (hj : j < S.a) (ψ : DirichletCharacter ℂ (S.p ^ j))
    (Z : SL(2, ZMod S.M)) {m : ℕ} (hm : ¬ S.p ∣ m) :
    cuspCoeff S (twistNewform S ψ) Z m = (ψ (S.M : ZMod (S.p ^ j)))⁻¹ * ψ m * newformCuspCoeff S Z
        m := by
  obtain ⟨c, hc, hca⟩ := exists_levelTw S ψ
  have hL : S.L = 6 * S.a := rfl
  let f₁ : ZMod (S.p ^ (j + 1)) → ℂ := fun x => if IsUnit x then 1 else 0
  let cst : ZMod (S.p ^ (j + 1)) →+* ZMod (S.p ^ j) :=
    ZMod.castHom (pow_dvd_pow _ (Nat.le_succ j)) _
  let f₂ : ZMod (S.p ^ (j + 1)) → ℂ := fun x => ψ (cst x) * f₁ x
  have hunit : ∀ n : ℕ, IsUnit (n : ZMod (S.p ^ (j + 1))) ↔ ¬ S.p ∣ n := by
    intro n
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd S.hp]
  have hG1 : HasQExp (⇑(twistNewform S ψ).toCuspForm) 1
      (fun n => (qExpansion 1 (twistNewform S ψ).toCuspForm).coeff n) :=
    fun τ => ModularForm.hasSum_qExpansion (f := (twistNewform S ψ).toCuspForm) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
  have hg1 : HasQExp (⇑(toNewform g).toCuspForm) 1
      (fun n => (qExpansion 1 ⇑g.f).coeff n) :=
    fun τ => ModularForm.hasSum_qExpansion (f := (toNewform g).toCuspForm) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
  have hΦ : ∀ τ, trSum (⇑(twistNewform S ψ).toCuspForm) f₁ τ = trSum (⇑(toNewform g).toCuspForm) f₂
      τ := by
    intro τ
    refine (hasQExp_trSum hG1 f₁ τ).unique ?_
    refine (hasQExp_trSum hg1 f₂).congr_coeff (funext fun n => ?_) τ
    by_cases hn : S.p ∣ n
    · have : ¬ IsUnit (n : ZMod (S.p ^ (j + 1))) := fun h => (hunit n).mp h hn
      simp [f₂, f₁, this]
    · have : IsUnit (n : ZMod (S.p ^ (j + 1))) := (hunit n).mpr hn
      simp only [f₂, f₁, this, ite_true, mul_one, one_mul, map_natCast, coeff_twistNewform S ψ hn]
  have hσ := isMLift_liftM S Z
  have H1 := hasQExp_trSum_slash S (twistNewform S ψ) hc (by omega) hσ f₁
  have H2 := hasQExp_trSum_slash S (toNewform g) S.hqM (by omega) hσ f₂
  have H := HasQExp.unique (by exact_mod_cast NeZero.pos S.M) H1
    (H2.congr_fun fun τ => by rw [hΦ])
  have hm' := congrFun H m
  set Mi : ZMod (S.p ^ (j + 1)) := (S.M : ZMod (S.p ^ (j + 1)))⁻¹ with hMidef
  have hMi : (S.M : ZMod (S.p ^ (j + 1))) * Mi = 1 :=
    ZMod.coe_mul_inv_eq_one _ (S.coprime_pow_M (j + 1)).symm
  have hu : IsUnit ((m : ZMod (S.p ^ (j + 1))) * Mi) :=
    ((hunit m).mpr hm).mul ⟨⟨Mi, S.M, by rw [mul_comm]; exact hMi, hMi⟩, rfl⟩
  have hψMi : ψ (cst Mi) = (ψ (S.M : ZMod (S.p ^ j)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_natCast cst, ← map_mul, mul_comm, hMi, map_one, map_one]
  simp only [f₂, f₁, hu, ite_true, mul_one, map_mul, map_natCast, hψMi] at hm'
  rw [hm']
  ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
