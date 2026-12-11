module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Coeff
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Infinity

import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount
import AnalyticRankExpDecay.Twists.Primitive.Local

/-!
# `U_p` and the period at the cusps, for a prime `p ∥ q`

Write `q = p M` with `p ∤ M`; `slashCoeff g σ n` is the `n`-th coefficient of `g ∣ σ` at width `q`.
The coefficients only depend on `σ` up to `Γ₀(q)` on the left (`slashCoeff_eq_of_mod`); if `p ∣ σ₁₀`
then `g ∣ σ` has period `M`, so `slashCoeff g σ n = 0` for `p ∤ n`
(`slashCoeff_eq_zero_of_not_dvd`). The Hecke operator `U_p` (with `g ∣ U_p = a(p) g`, as `p ∣ q`)
evaluated at a cusp `σ ≡ 1 (mod p)` gives `a(p) slashCoeff g σ m = slashCoeff g γ (p m)` with
`γ = [[σ₀₀, σ₀₁/p], [p σ₁₀, σ₁₁]]` (`up_slashCoeff`).

## Main results

* `slashCoeff_eq_of_mod`: `slashCoeff g ρ = slashCoeff g y` when `ρ y⁻¹ ∈ Γ₀(q)`, tested modulo `p`
  and `M`.
* `slashCoeff_eq_zero_of_not_dvd`: vanishing of the coefficients prime to `p` when `p ∣ σ₁₀`.
* `up_slashCoeff`: `U_p` at a cusp `σ ≡ 1 (mod p)`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact

open Hecke

variable (g : HolomorphicNewform)

theorem slash_eq_of_dvd {σ σ' : SL(2, ℤ)} (h : (g.q : ℤ) ∣ (σ' * σ⁻¹) 1 0) :
    ⇑g.f ∣[(g.k : ℤ)] σ' = ⇑g.f ∣[(g.k : ℤ)] σ := by
  have hγ : σ' * σ⁻¹ ∈ Gamma0 g.q :=
    Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  conv_lhs => rw [show σ' = (σ' * σ⁻¹) * σ by group]
  rw [SlashAction.slash_mul, slash_Gamma0 g hγ]

theorem slashCoeff_eq_of_dvd {σ σ' : SL(2, ℤ)} (h : (g.q : ℤ) ∣ (σ' * σ⁻¹) 1 0) :
    slashCoeff g σ' = slashCoeff g σ := by
  funext n
  exact (slashCoeff_unique g σ' (c := slashCoeff g σ)
    (fun τ => by rw [slash_eq_of_dvd g h]; exact hasSum_slashCoeff g σ τ) n).symm

theorem mul_inv_apply_one_zero (A B : SL(2, ℤ)) :
    (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

variable {g}

variable {p M : ℕ}

/-- The coefficients agree at `ρ` and `y` when `p ∣ ρ₁₀`, `p ∣ y₁₀` and `ρ y⁻¹` is upper triangular
modulo `M`. -/
theorem slashCoeff_eq_of_mod (hqM : g.q = p * M) (hcop : Nat.Coprime p M) {ρ y : SL(2, ℤ)}
    (hρ : (p : ℤ) ∣ ρ 1 0) (hy : (p : ℤ) ∣ y 1 0)
    (hM : (M : ℤ) ∣ ρ 1 0 * y 1 1 - ρ 1 1 * y 1 0) : slashCoeff g ρ = slashCoeff g y := by
  apply slashCoeff_eq_of_dvd
  rw [mul_inv_apply_one_zero, hqM]
  push_cast
  exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop)
    (dvd_sub (dvd_mul_of_dvd_left hρ _) (dvd_mul_of_dvd_right hy _)) hM

/-- If `p ∣ σ₁₀` then `g ∣ σ` has period `M`, so its coefficients prime to `p` vanish. -/
theorem slashCoeff_eq_zero_of_not_dvd (hp : p.Prime) (hqM : g.q = p * M) {σ : SL(2, ℤ)}
    (hσ : (p : ℤ) ∣ σ 1 0) {n : ℕ} (hn : ¬ p ∣ n) : slashCoeff g σ n = 0 := by
  have hT : slashCoeff g (σ * ModularGroup.T ^ (M : ℤ)) = slashCoeff g σ := by
    apply slashCoeff_eq_of_dvd
    have : ((σ * ModularGroup.T ^ (M : ℤ)) * σ⁻¹) 1 0 = -(M : ℤ) * σ 1 0 ^ 2 := by
      rw [mul_inv_apply_one_zero]
      simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [this]
    obtain ⟨t, ht⟩ := hσ
    rw [ht, hqM]
    push_cast
    exact ⟨-(t ^ 2 * p), by ring⟩
  have h := slashCoeff_mul_T_zpow g σ (M : ℤ) n
  rw [hT] at h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hM0 : (M : ℂ) ≠ 0 := by
    intro h0
    have : g.q = 0 := by
      rw [hqM]
      exact_mod_cast (by rw [Nat.cast_mul, h0, mul_zero] : ((p * M : ℕ) : ℂ) = 0)
    exact NeZero.ne g.q this
  have he : cexp (2 * Real.pi * Complex.I * ((M : ℤ) : ℂ) / g.q) ^ n =
      cexp (2 * Real.pi * Complex.I * n / p) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hqM]
    push_cast
    field_simp
  rw [he] at h
  have hne : cexp (2 * Real.pi * Complex.I * n / p) ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    apply hn
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * n = (2 * Real.pi * Complex.I) * (k * p) := by
      rw [div_eq_iff hp0] at hk
      linear_combination hk
    have h3 : (n : ℂ) = k * p := mul_left_cancel₀ hpi h2
    have h4 : (n : ℤ) = k * p := by exact_mod_cast h3
    exact Int.natCast_dvd_natCast.mp ⟨k, by rw [h4]; ring⟩
  have h5 : (1 - cexp (2 * Real.pi * Complex.I * n / p)) * slashCoeff g σ n = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd (sub_eq_zero.mp h6).symm hne
  · exact h6

/-! ### `U_p` -/

/-- `U_p` as an identity of functions: `a(p) g = ∑_{j < p} g ∣[k] [[1, M j], [0, p]]`. -/
theorem up_slash (hp : p.Prime) (hpq : p ∣ g.q) (hpM : ¬ p ∣ M) :
    aCoef g p • ⇑g.f = ∑ j ∈ Finset.range p, ⇑g.f ∣[(g.k : ℤ)] αFin M p hp.pos j := by
  funext τ
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, slash_αFin_apply]
  set Q := Function.Periodic.qParam 1 (τ : ℂ)
  set a := aCoef g
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have HFin : HasSum (fun m => (p : ℂ) * a (p * m) * Q ^ m)
      (∑ j ∈ Finset.range p, g.f (αFin M p hp.pos j • τ)) := by
    have h := hasSum_sum (s := Finset.range p)
      (fun j _ => hasSum_aCoef g (αFin M p hp.pos j • τ))
    simp only [← Finset.mul_sum, sum_qParam_αFin M hp hpM τ] at h
    rw [← hinj.hasSum_iff] at h
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos]
      ring
    · intro x hx
      have : ¬ p ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
      simp [this]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have H := HFin.mul_left (p : ℂ)⁻¹
  have H' : HasSum (fun m => a p * (a m * Q ^ m))
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, g.f (αFin M p hp.pos j • τ)) := by
    convert H using 1
    funext m
    have := qExpansion_coeff_prime_mul_of_dvd g hp hpq m
    simp only [a, aCoef] at this ⊢
    rw [this]
    field_simp
  rw [← Finset.mul_sum]
  exact ((hasSum_aCoef g τ).mul_left (a p)).unique H'

theorem sum_qParam_up (hp : p.Prime) (hqM : g.q = p * M) (τ : ℍ) (m : ℕ) :
    ∑ j ∈ Finset.range p,
        Function.Periodic.qParam (g.q : ℝ) ((αFin M p hp.pos j • τ : ℍ) : ℂ) ^ (p * m) =
      if p ∣ m then (p : ℂ) * Function.Periodic.qParam (g.q : ℝ) τ ^ m else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (g.q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g.q
  have hM0 : (M : ℂ) ≠ 0 := by
    intro h0; apply hq0; rw [hqM]; push_cast; rw [h0, mul_zero]
  have hterm : ∀ j ∈ Finset.range p,
      Function.Periodic.qParam (g.q : ℝ) ((αFin M p hp.pos j • τ : ℍ) : ℂ) ^ (p * m) =
        cexp (2 * Real.pi * Complex.I * m * τ / g.q) *
          cexp (2 * Real.pi * Complex.I * j * (m : ℤ) / p) := by
    intro j _
    rw [coe_αFin_smul]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hqM]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, CuspDirichlet.sum_exp_orthogonality hp.pos]
  by_cases h : p ∣ m
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h, mul_comm]
    congr 1
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h, mul_zero]

/-- **`U_p` at a cusp `σ ≡ 1 (mod p)`.** -/
theorem up_slashCoeff (hp : p.Prime) (hqM : g.q = p * M) (hpM : ¬ p ∣ M) (σ : SL(2, ℤ))
    (hσ : ∀ i j : Fin 2, (p : ℤ) ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :
    ∃ γ : SL(2, ℤ), γ 1 0 = p * σ 1 0 ∧ γ 1 1 = σ 1 1 ∧ ∀ m : ℕ,
      aCoef g p * slashCoeff g σ m = if p ∣ m then slashCoeff g γ (p * m) else 0 := by
  have hp0 : 0 < p := hp.pos
  have hpq : p ∣ g.q := ⟨M, hqM⟩
  obtain ⟨b', hb'⟩ : (p : ℤ) ∣ σ 0 1 := by simpa using hσ 0 1
  obtain ⟨c', hc'⟩ : (p : ℤ) ∣ σ 1 0 := by simpa using hσ 1 0
  obtain ⟨e, he⟩ : (p : ℤ) ∣ σ 1 1 - σ 0 0 := by
    have h1 := hσ 0 0; have h2 := hσ 1 1
    simp only [Fin.isValue, one_apply_eq] at h1 h2
    have := dvd_sub h2 h1
    simpa using this
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rwa [Matrix.det_fin_two] at this
  let γF : ℕ → SL(2, ℤ) := fun j => ⟨!![σ 0 0 + M * j * σ 1 0,
    b' + M * j * e - M ^ 2 * j ^ 2 * c'; p * σ 1 0, σ 1 1 - M * j * σ 1 0], by
    rw [Matrix.det_fin_two_of]
    have he' : σ 1 1 = σ 0 0 + p * e := by linear_combination he
    rw [hb', hc', he'] at hdetσ
    rw [hc', he']
    linear_combination hdetσ⟩
  have hco : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) :=
    fun A i j => rfl
  have hF : ∀ j, αFin M p hp0 j * (σ : GL (Fin 2) ℝ) =
      (γF j : GL (Fin 2) ℝ) * αFin M p hp0 j := by
    intro j
    have he' : (σ 1 1 : ℝ) = σ 0 0 + p * e := by
      exact_mod_cast (by linear_combination he : σ 1 1 = σ 0 0 + p * e)
    have hb'' : (σ 0 1 : ℝ) = p * b' := by exact_mod_cast hb'
    have hc'' : (σ 1 0 : ℝ) = p * c' := by exact_mod_cast hc'
    ext i k
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco]
    fin_cases i <;> fin_cases k <;>
      simp [αFin, γF, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        ] <;>
      simp only [he', hb'', hc''] <;> ring
  have hγj : ∀ j, (g.q : ℤ) ∣ ((γF j) * (γF 0)⁻¹) 1 0 := by
    intro j
    rw [mul_inv_apply_one_zero, hqM]
    simp only [γF, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      ]
    push_cast
    exact ⟨j * σ 1 0 ^ 2, by ring⟩
  have hγ0 : (p : ℤ) ∣ (γF 0) 1 0 := ⟨σ 1 0, rfl⟩
  set F := ⇑g.f
  set k : ℤ := (g.k : ℤ)
  have hslash : aCoef g p • (F ∣[k] σ) =
      ∑ j ∈ Finset.range p, (F ∣[k] γF 0) ∣[k] αFin M p hp0 j := by
    have h := congrArg (fun G => G ∣[k] σ) (up_slash hp hpq hpM)
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash] at h
    rw [h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hF j, SlashAction.slash_mul,
      ← ModularForm.SL_slash, slash_eq_of_dvd g (hγj j)]
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hp0 h
  have hp0C : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : ∀ τ : ℍ, HasSum (fun m => (if p ∣ m then slashCoeff g (γF 0) (p * m) else 0) *
      Function.Periodic.qParam (g.q : ℝ) τ ^ m) (aCoef g p * (F ∣[k] σ) τ) := by
    intro τ
    set Q := Function.Periodic.qParam (g.q : ℝ) (τ : ℂ)
    have HF : HasSum (fun m => (if p ∣ m then (p : ℂ) * slashCoeff g (γF 0) (p * m) else 0) * Q ^ m)
        (∑ j ∈ Finset.range p, (F ∣[k] γF 0) (αFin M p hp0 j • τ)) := by
      have h := hasSum_sum (s := Finset.range p)
        (fun j _ => hasSum_slashCoeff g (γF 0) (αFin M p hp0 j • τ))
      simp only [← Finset.mul_sum] at h
      rw [← hinj.hasSum_iff] at h
      · convert h using 1
        funext m
        simp only [Function.comp_apply]
        rw [sum_qParam_up hp hqM τ m]
        split_ifs <;> ring
      · intro y hy
        have : ¬ p ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
        simp [slashCoeff_eq_zero_of_not_dvd hp hqM hγ0 this]
    have hval := congrFun hslash τ
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, slash_αFin_apply] at hval
    rw [hval, ← Finset.mul_sum]
    convert HF.mul_left (p : ℂ)⁻¹ using 1
    funext m
    split_ifs
    · field_simp
    · simp
  have hcoef : ∀ n, aCoef g p * slashCoeff g σ n = if p ∣ n then slashCoeff g (γF 0) (p * n) else
      0 := by
    intro n
    have :=
        slashCoeff_unique g σ (c := fun m => (if p ∣ m then slashCoeff g (γF 0) (p * m) else 0) +
        (1 - aCoef g p) * slashCoeff g σ m)
      (fun τ => by
        have h2 := (key τ).add ((hasSum_slashCoeff g σ τ).mul_left (1 - aCoef g p))
        convert h2 using 1
        · funext m; ring
        · ring) n
    linear_combination -this
  exact ⟨γF 0, rfl, by simp [γF], hcoef⟩

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact
