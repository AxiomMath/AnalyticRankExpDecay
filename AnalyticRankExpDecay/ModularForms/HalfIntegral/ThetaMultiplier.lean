/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/ModularForms/HalfIntegral/Basic.lean`.
-/

module


public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import Mathlib.Tactic.Lemma
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic -- shake: keep
public import Mathlib.NumberTheory.ModularForms.Bounds -- shake: keep

/-!
# Shimura's theta multiplier

Shimura's multiplier `ε_d` (`1` for `d ≡ 1 mod 4`, `i` for `d ≡ 3 mod 4`) and the automorphy
factor of weight `1/2`, `j(γ, z) = (c/d) ε_d⁻¹ (c z + d)^{1/2}` for `γ = (a b; c d)` (Shimura 1973,
pp. 442–447), with the elementary facts about `Γ₀(4)`, the Kronecker symbol and the principal
square root that the cocycle law of `AnalyticRankExpDecay.ModularForms.HalfIntegral.ThetaCocycle` uses.

## Main results

- `AnalyticRankExpDecay.HalfIntegral.shimuraEps`, `AnalyticRankExpDecay.HalfIntegral.shimuraJ`: `ε_d` and `j(γ, z)`.
- `AnalyticRankExpDecay.HalfIntegral.norm_shimuraJ_of_mem_gamma0`: `‖j(γ, z)‖ = ‖c z + d‖^{1/2}` on `Γ₀(4)`.
- `AnalyticRankExpDecay.HalfIntegral.shimuraJ_neg_one`, `AnalyticRankExpDecay.HalfIntegral.shimuraJ_one`,
  `AnalyticRankExpDecay.HalfIntegral.shimuraJ_T`: the values at `-1`, `1` and `T`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. (2) 97 (1973), 440–481.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup Topology UpperHalfPlane

open scoped Manifold MatrixGroups ModularForm Pointwise Real

namespace AnalyticRankExpDecay.HalfIntegral

/-! ### Shimura's multiplier, the Kronecker symbol and half-integer powers -/

/-- Shimura's multiplier $\epsilon_d$ on integers: `1` when $d \equiv 1 \pmod 4$,
`Complex.I` when $d \equiv 3 \pmod 4$, and `0` when $d$ is even. -/
@[expose] def shimuraEps (d : ℤ) : ℂ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then Complex.I else 0

/-- Definitional equation for `shimuraEps`. -/
lemma shimuraEps_def (d : ℤ) :
    shimuraEps d = if d % 4 = 1 then 1 else if d % 4 = 3 then Complex.I else 0 := rfl

@[simp] lemma shimuraEps_of_emod_four_eq_one {d : ℤ} (hd : d % 4 = 1) : shimuraEps d = 1 := by
  simp [shimuraEps_def, hd]

@[simp] lemma shimuraEps_of_emod_four_eq_three {d : ℤ} (hd : d % 4 = 3) :
    shimuraEps d = Complex.I := by simp [shimuraEps_def, hd]

@[simp] lemma shimuraEps_of_even {d : ℤ} (hd : Even d) : shimuraEps d = 0 := by
  obtain ⟨k, rfl⟩ := hd; rw [shimuraEps_def]; split_ifs <;> first | exfalso; omega | rfl

@[simp, grind =] lemma shimuraEps_one : shimuraEps 1 = 1 :=
  shimuraEps_of_emod_four_eq_one (by decide)

@[simp, grind =] lemma shimuraEps_neg_one : shimuraEps (-1) = Complex.I :=
  shimuraEps_of_emod_four_eq_three (by decide)

lemma odd_emod_four_eq_one_or_three {d : ℤ} (hd : Odd d) : d % 4 = 1 ∨ d % 4 = 3 := by
  rw [Int.odd_iff] at hd; omega

/-- For odd $d$, $\lVert \epsilon_d \rVert = 1$. -/
lemma norm_shimuraEps_of_odd {d : ℤ} (hd : Odd d) : ‖shimuraEps d‖ = 1 := by
  rcases odd_emod_four_eq_one_or_three hd with h | h <;> simp [h]

/-- For odd $d$, $\epsilon_{-d} = i \epsilon_d^{-1}$. -/
lemma shimuraEps_neg_of_odd {d : ℤ} (hd : Odd d) :
    shimuraEps (-d) = Complex.I * (shimuraEps d)⁻¹ := by
  rcases odd_emod_four_eq_one_or_three hd with h | h
  · simp [h, show (-d) % 4 = 3 by omega]
  · simp [h, show (-d) % 4 = 1 by omega]

lemma mem_gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma odd_of_mul_sub_even_eq_one (a b c : ℤ) (h : a * b - 2 * c = 1) : Odd b := by
  rw [Int.odd_iff]
  have hm := congrArg (· % 2) (show a * b = 1 + 2 * c by linear_combination h)
  rw [Int.mul_emod] at hm; rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp_all

/-- For $\gamma \in \Gamma_0(4)$, the lower-right entry $\gamma_{1,1}$ is odd. -/
lemma odd_apply_one_one_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 1 1) := by
  obtain ⟨k, hk⟩ := (mem_gamma0_iff 4 γ).mp hγ
  have hdet := sl_det_eq_one γ; rw [hk] at hdet
  exact odd_of_mul_sub_even_eq_one (γ 0 0) (γ 1 1) (2 * γ 0 1 * k)
    (by push_cast at hdet; linear_combination hdet)

lemma kroneckerSym_sq_eq_one_of_sl (δ : SL(2, ℤ)) :
    (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ 2 = 1 := by
  have hcop : (δ 1 0).gcd (δ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-δ 0 1, δ 0 0, by linear_combination sl_det_eq_one δ⟩
  rcases TauCeti.kroneckerSym_trichotomy (δ 1 0) (δ 1 1) with h | h | h
  · exact absurd (TauCeti.kroneckerSym_eq_zero_iff.mp h) (not_not.mpr hcop)
  · simp [h]
  · simp [h]

/-- For $\gamma \in \Gamma_0(4)$, the Kronecker symbol $(\gamma_{1,0} / \gamma_{1,1})$ has complex
norm `1` and $\gamma_{1,1}$ is odd. -/
lemma norm_kroneckerSym_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    ‖(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)‖ = 1 ∧ Odd (γ 1 1) := by
  refine ⟨?_, odd_apply_one_one_of_mem_gamma0 hγ⟩
  have hsq : ‖(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, HalfIntegral.kroneckerSym_sq_eq_one_of_sl γ, norm_one]
  nlinarith [norm_nonneg (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)]

private lemma norm_cpow_of_im_zero {w s : ℂ} (hw : w ≠ 0) (hs : s.im = 0) :
    ‖w ^ s‖ = ‖w‖ ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hs, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

lemma cpow_half_neg_one : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show Real.pi * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp

/-- Shimura's half-integral weight automorphy factor
$j(\gamma, z) = (c/d)\,\epsilon_d^{-1}\,(cz + d)^{1/2}$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$
and $z \in \mathbb{H}$. -/
@[expose] noncomputable def shimuraJ (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹ *
    (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)

/-- Definitional equation for `shimuraJ`. -/
lemma shimuraJ_def (γ : SL(2, ℤ)) (z : ℍ) :
    shimuraJ γ z = (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹ *
      (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ) := rfl

@[simp, grind =] lemma shimuraJ_one (z : ℍ) : shimuraJ 1 z = 1 := by simp [shimuraJ_def]

@[simp, grind =] lemma shimuraJ_T (z : ℍ) : shimuraJ ModularGroup.T z = 1 := by
  have h10 : ModularGroup.T 1 0 = 0 := rfl; have h11 : ModularGroup.T 1 1 = 1 := rfl
  rw [shimuraJ_def, ModularGroup.denom_apply, h10, h11]; simp

@[simp, grind =] lemma shimuraJ_neg_one (z : ℍ) : shimuraJ (-1) z = 1 := by
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) z = -1 := by simp [UpperHalfPlane.denom]
  rw [shimuraJ_def, hden, cpow_half_neg_one]; simp

/-- For $\gamma \in \Gamma_0(4)$, $\lVert j(\gamma, z) \rVert = \lVert cz + d \rVert^{1/2}$. -/
lemma norm_shimuraJ_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (z : ℍ) : ‖shimuraJ γ z‖ = ‖UpperHalfPlane.denom γ z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hkron, hodd⟩ := norm_kroneckerSym_of_gamma0 hγ
  rw [shimuraJ_def, norm_mul, norm_mul, hkron, one_mul, norm_inv, norm_shimuraEps_of_odd hodd,
    inv_one, one_mul, norm_cpow_of_im_zero (UpperHalfPlane.denom_ne_zero γ z) (by simp)]; simp

/-- For $\gamma \in \Gamma_0(4)$, $j(\gamma, z) \neq 0$. -/
lemma shimuraJ_ne_zero_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (z : ℍ) : shimuraJ γ z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_shimuraJ_of_mem_gamma0 hγ]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ z)) _).ne'

end AnalyticRankExpDecay.HalfIntegral

end
