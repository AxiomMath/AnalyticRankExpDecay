module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Parameter
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Tame
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Wild

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Tower
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# A parameter with trivial symmetric square at every prime `p ≥ 5`

For `p ≥ 5` and `K = ℚ_p(√p*)` we construct `ρ = Ind_{W_K}^{W} θ` with `θ = θ_w ψ χ` on `W_K`:
`θ_w = ι ∘ thetaW s` is the wild character of `TrivialSymSquare/Wild` (anti-invariant under
conjugation by `s` by construction), `ψ(g) = gγ/γ` with `γ² = d` the Gauss sum, and
`χ(g) = i^{m·deg g}`, `m = (p-1)/2`, so that `ψχ` is anti-invariant and `ψχ(s²) = -1`. Hence
`det ρ = 1`. Inertia contains `a` (fixing `ζ` and moving `β = B^{1/p}`,
`exists_inertia_moving_beta`) with `ρ(a) = diag(θ(a), θ(a)⁻¹)`, `θ(a)² ≠ 1`, and `s` with
`ρ(s) = [[0, -1], [1, 0]]`, so the criterion `isSqTrivialParameter_of_inertia` applies.

## Main results

* `rhoFive`: the parameter at `p ≥ 5`.
* `isSqTrivialParameter_rhoFive`: it has trivial symmetric square.
* `sqTrivialParameter_exists_of_five_le`: a parameter with trivial symmetric square at every prime
  `p ≥ 5`.

## References

* C. J. Bushnell, G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, Berlin, 2006.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

/-! ### The element `s` -/

open Classical in
/-- An inertia element with `ε = -1` (when `p ≠ 2`). -/
noncomputable def oddInertia : G :=
  if h : ∃ σ : G, IsPadicInertia σ ∧ epsG σ = -1 then h.choose else 1

lemma oddInertia_inertia : IsPadicInertia (oddInertia (p := p)) := by
  unfold oddInertia; split_ifs with h
  · exact h.choose_spec.1
  · exact isPadicInertia_one

lemma oddInertia_eps (hp2 : p ≠ 2) : epsG (oddInertia (p := p)) = -1 := by
  have h := exists_inertia_epsG_neg (p := p) hp2
  unfold oddInertia; rw [dite_eq_left h]; exact h.choose_spec.2

lemma inertia_mem_weil {σ : G} (h : IsPadicInertia σ) : σ ∈ weilGroup p :=
  ⟨0, 0, (isPadicInertia_iff_frobeniusRelation σ).mp h⟩

/-- `s` in the Weil group. -/
noncomputable def oddInertiaWeil : weilGroup p := ⟨oddInertia, inertia_mem_weil oddInertia_inertia⟩

lemma oddInertiaWeil_deg : frobDegree (oddInertiaWeil (p := p)) = 0 :=
    frobDegree_of_isPadicInertia oddInertia_inertia

lemma oddInertiaWeil_i (hp2 : p ≠ 2) : ((oddInertiaWeil (p := p) : weilGroup p) : G) sqrtNegOne =
    sqrtNegOne :=
  galois_sqrtNegOne_of_inertia hp2 oddInertia_inertia

lemma oddInertiaWeil_epsW (hp2 : p ≠ 2) : epsW (oddInertiaWeil (p := p)) = -1 := oddInertia_eps hp2

lemma oddInertiaWeil_inv_i (hp2 : p ≠ 2) : ((oddInertiaWeil (p := p) : weilGroup p) : G)⁻¹
    sqrtNegOne = sqrtNegOne :=
  LocalParameters.inv_apply_eq (oddInertiaWeil_i hp2)

lemma exists_sign_oddInertiaWeil_gammaL (hp2 : p ≠ 2) : ∃ e : 𝕃, (e = 1 ∨ e = -1) ∧
    ((oddInertiaWeil (p := p) : weilGroup p) : G) gammaL = e * sqrtNegOne * gammaL := by
  rcases galois_gammaL_of_eps_neg (oddInertia_eps (p := p) hp2) with h | h
  · exact ⟨1, Or.inl rfl, by change oddInertia gammaL = _; rw [h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by change oddInertia gammaL = _; rw [h]; ring⟩

/-- `(s⁻¹ g s)(γ) = (-1)^{m deg g} g(γ)` for `g ∈ W_K`. -/
lemma gamma_conj (hp2 : p ≠ 2) (g : weilGroup p) (hg : epsG (g : G) = 1) :
    ((oddInertiaWeil⁻¹ * g * oddInertiaWeil : weilGroup p) : G) gammaL =
      (-1 : 𝕃) ^ ((halfDown p : ℤ) * frobDegree g) * (g : G) gammaL := by
  obtain ⟨e, he, hse⟩ := exists_sign_oddInertiaWeil_gammaL (p := p) hp2
  obtain ⟨u, hu, hgu⟩ : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧ (g : G) gammaL = u * gammaL := by
    rcases galois_gammaL_of_eps hg with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hinv : ((oddInertiaWeil (p := p) : weilGroup p) : G)⁻¹ gammaL = -e * sqrtNegOne *
      gammaL := by
    apply LocalParameters.inv_apply_eq
    rw [map_mul, map_mul, map_neg, LocalParameters.map_sign he, oddInertiaWeil_i hp2, hse]
    have : -e * sqrtNegOne * (e * sqrtNegOne * gammaL (p := p)) = -(e * e) * sqrtNegOne ^ 2 *
        gammaL := by
      ring
    rw [this, he2, sqrtNegOne_sq]; ring
  set n := (halfDown p : ℤ) * frobDegree g
  have hn := LocalParameters.neg_one_zpow_cases (p := p) n
  have h1 : (g : G) (e * sqrtNegOne * gammaL) = e * ((-1) ^ n * sqrtNegOne) * (u * gammaL) := by
    rw [map_mul, map_mul, LocalParameters.map_sign he, galois_sqrtNegOne_frob hp2, hgu]
  have h2 : ((oddInertiaWeil (p := p) : weilGroup p) : G)⁻¹
      (e * ((-1) ^ n * sqrtNegOne) * (u * gammaL)) =
      e * ((-1) ^ n * sqrtNegOne) * (u * (-e * sqrtNegOne * gammaL)) := by
    simp only [map_mul]
    rw [LocalParameters.map_sign he, LocalParameters.map_sign hn, oddInertiaWeil_inv_i hp2,
      LocalParameters.map_sign hu, hinv]
  change ((oddInertiaWeil (p := p) : weilGroup p) : G)⁻¹
    ((g : G) (((oddInertiaWeil (p := p) : weilGroup p) : G) gammaL)) = _
  rw [hse, h1, h2, hgu]
  have : e * ((-1) ^ n * sqrtNegOne) * (u * (-e * sqrtNegOne * gammaL (p := p))) =
      -(e * e) * sqrtNegOne ^ 2 * ((-1) ^ n * (u * gammaL)) := by ring
  rw [this, he2, sqrtNegOne_sq]; ring

/-! ### The characters -/

/-- `ι : ℤ/p → ℂ`, `a ↦ e^{2πi a/p}`. -/
noncomputable def expAddChar : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one

lemma expAddChar_eq_one_iff (a : ZMod p) : expAddChar a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rw [expAddChar, AddChar.zmodChar_apply] at h
    have := ((Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one_iff_dvd _).mp h
    exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt a))
  · rintro rfl; exact AddChar.map_zero_eq_one _

lemma mem_weilK_iff (g : weilGroup p) : g ∈ weilK (p := p) ↔ epsW g = 1 := MonoidHom.mem_ker

open Classical in
/-- `ι ∘ θ_w`, extended by `0` off `W_K`. -/
noncomputable def wildC (g : weilGroup p) : ℂ :=
  if h : g ∈ weilK (p := p) then expAddChar (Multiplicative.toAdd (thetaW oddInertiaWeil ⟨g, h⟩))
      else 0

open Classical in
/-- `ψ(g) = gγ/γ`. -/
noncomputable def psiC (g : weilGroup p) : ℂ := if (g : G) gammaL = gammaL then 1 else -1

/-- `χ(g) = i^{m deg g}`. -/
noncomputable def chiC (g : weilGroup p) : ℂ := Complex.I ^ ((halfDown p : ℤ) * frobDegree g)

/-- `θ = θ_w ψ χ`. -/
noncomputable def thetaC (g : weilGroup p) : ℂ := wildC g * psiC g * chiC g

lemma wildC_mul {g h : weilGroup p} (hg : g ∈ weilK (p := p)) (hh : h ∈ weilK (p := p)) :
    wildC (g * h) = wildC g * wildC h := by
  rw [wildC, wildC, wildC, dite_eq_left (mul_mem hg hh), dite_eq_left hg, dite_eq_left hh,
    show (⟨g * h, mul_mem hg hh⟩ : weilK (p := p)) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, map_mul, toAdd_mul,
    AddChar.map_add_eq_mul]

lemma psiC_mul (hp2 : p ≠ 2) {g h : weilGroup p} (hg : epsG (g : G) = 1) (hh : epsG (h : G) = 1) :
    psiC (g * h) = psiC g * psiC h := by
  have hne := gammaL_ne_zero (p := p) hp2
  have hne1 : gammaL (p := p) ≠ -gammaL := fun h => hne (by linear_combination h / 2)
  have hne2 : -gammaL (p := p) ≠ gammaL := fun h => hne1 h.symm
  have e : ((g * h : weilGroup p) : G) gammaL = (g : G) ((h : G) gammaL) := rfl
  rcases galois_gammaL_of_eps hg with h1 | h1 <;> rcases galois_gammaL_of_eps hh with h2 | h2 <;>
    simp [psiC, h1, h2, map_neg, hne2]

lemma chiC_mul (g h : weilGroup p) : chiC (g * h) = chiC g * chiC h := by
  rw [chiC, chiC, chiC, frobDegree_mul, mul_add, zpow_add₀ Complex.I_ne_zero]

lemma thetaC_mul (hp2 : p ≠ 2) {g h : weilGroup p} (hg : epsW g = 1) (hh : epsW h = 1) :
    thetaC (g * h) = thetaC g * thetaC h := by
  rw [thetaC, thetaC, thetaC, wildC_mul ((mem_weilK_iff g).mpr hg) ((mem_weilK_iff h).mpr hh),
    psiC_mul hp2 hg hh, chiC_mul]
  ring

lemma thetaC_one : thetaC (1 : weilGroup p) = 1 := by
  have h1 : (1 : weilGroup p) ∈ weilK (p := p) := one_mem _
  have hdeg : frobDegree (1 : weilGroup p) = 0 := frobDegree_of_isPadicInertia isPadicInertia_one
  rw [thetaC, wildC, dite_eq_left h1, show (⟨1, h1⟩ : weilK (p := p)) = 1 from rfl, map_one,
      toAdd_one,
    AddChar.map_zero_eq_one, psiC, chiC, hdeg, mul_zero, zpow_zero]
  simp

/-! ### The two relations -/

lemma thetaW_conj (g : weilK (p := p)) :
    Multiplicative.toAdd (thetaW oddInertiaWeil (conjS oddInertiaWeil g)) + Multiplicative.toAdd
        (thetaW oddInertiaWeil g) = 0 := by
  have hs2 : (oddInertiaWeil (p := p) * oddInertiaWeil) ∈ weilK (p := p) := by
    rw [mem_weilK_iff, map_mul]
    rcases Int.units_eq_one_or (epsW (oddInertiaWeil (p := p))) with h | h <;> rw [h] <;> rfl
  have hcc : conjS oddInertiaWeil (conjS oddInertiaWeil g) =
      (⟨oddInertiaWeil * oddInertiaWeil, hs2⟩ : weilK (p := p))⁻¹ * g *
      ⟨oddInertiaWeil * oddInertiaWeil, hs2⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjS, MonoidHom.coe_mk, OneHom.coe_mk]
    group
  have key : thetaW0 (conjS oddInertiaWeil (conjS oddInertiaWeil g)) = thetaW0 g := by
    rw [hcc, map_mul, map_mul, map_inv, mul_comm (thetaW0 _)⁻¹ (thetaW0 g), inv_mul_cancel_right]
  have hprod : thetaW oddInertiaWeil (conjS oddInertiaWeil g) * thetaW oddInertiaWeil g = 1 := by
    rw [thetaW, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, key]
    group
  rw [← toAdd_mul, hprod, toAdd_one]

lemma wildC_conj {g : weilGroup p} (hg : g ∈ weilK (p := p)) :
    wildC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * wildC g = 1 := by
  have hc : oddInertiaWeil⁻¹ * g * oddInertiaWeil ∈ weilK (p := p) :=
      (conjS oddInertiaWeil ⟨g, hg⟩).2
  rw [wildC, wildC, dite_eq_left hc, dite_eq_left hg, ← AddChar.map_add_eq_mul,
    show (⟨oddInertiaWeil⁻¹ * g * oddInertiaWeil, hc⟩ : weilK (p := p)) = conjS oddInertiaWeil
        ⟨g, hg⟩ from rfl, thetaW_conj,
    AddChar.map_zero_eq_one]

lemma frobDegree_conj (g : weilGroup p) : frobDegree (oddInertiaWeil⁻¹ * g * oddInertiaWeil) =
    frobDegree g := by
  have h : frobDegree (oddInertiaWeil (p := p))⁻¹ + frobDegree (oddInertiaWeil (p := p)) = 0 := by
    rw [← frobDegree_mul, inv_mul_cancel]
    exact frobDegree_of_isPadicInertia (p := p) isPadicInertia_one
  rw [frobDegree_mul, frobDegree_mul]; linarith

lemma chiC_conj (g : weilGroup p) :
    chiC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * chiC g = (-1 : ℂ) ^
        ((halfDown p : ℤ) * frobDegree g) := by
  rw [chiC, chiC, frobDegree_conj, ← mul_zpow, Complex.I_mul_I]

lemma psiC_conj (hp2 : p ≠ 2) {g : weilGroup p} (hg : epsG (g : G) = 1) :
    psiC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * psiC g = (-1 : ℂ) ^
        ((halfDown p : ℤ) * frobDegree g) := by
  have hc := gamma_conj hp2 g hg
  have hne := gammaL_ne_zero (p := p) hp2
  have hne1 : gammaL (p := p) ≠ -gammaL := fun h => hne (by linear_combination h / 2)
  have hne2 : -gammaL (p := p) ≠ gammaL := fun h => hne1 h.symm
  rcases Int.even_or_odd ((halfDown p : ℤ) * frobDegree g) with hn | hn
  · rw [hn.neg_one_zpow, one_mul] at hc
    rw [hn.neg_one_zpow, psiC, psiC, hc]
    split_ifs <;> norm_num
  · rw [hn.neg_one_zpow, neg_one_mul] at hc
    rw [hn.neg_one_zpow, psiC, psiC, hc]
    rcases galois_gammaL_of_eps hg with h | h <;> simp [h, hne2]

/-- **Anti-invariance.** -/
lemma thetaC_conj (hp2 : p ≠ 2) {g : weilGroup p} (hg : epsW g = 1) :
    thetaC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * thetaC g = 1 := by
  have h1 := wildC_conj ((mem_weilK_iff g).mpr hg)
  have h2 := psiC_conj hp2 (g := g) hg
  have h3 := chiC_conj g
  have h4 : ((-1 : ℂ) ^ ((halfDown p : ℤ) * frobDegree g)) * (-1) ^
      ((halfDown p : ℤ) * frobDegree g) = 1 := by
    rw [← mul_zpow]; norm_num
  calc thetaC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * thetaC g
      = (wildC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * wildC g) *
          (psiC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * psiC g) *
          (chiC (oddInertiaWeil⁻¹ * g * oddInertiaWeil) * chiC g) := by unfold thetaC; ring
    _ = 1 := by rw [h1, h2, h3, one_mul, h4]

lemma epsW_oddInertiaWeil_sq (hp2 : p ≠ 2) : epsW (oddInertiaWeil (p := p) * oddInertiaWeil) =
    1 := by
  rw [map_mul, oddInertiaWeil_epsW hp2]; rfl

/-- `θ(s²) = -1`. -/
lemma thetaC_oddInertiaWeil_sq (hp2 : p ≠ 2) : thetaC (oddInertiaWeil (p := p) * oddInertiaWeil) =
    -1 := by
  obtain ⟨e, he, hse⟩ := exists_sign_oddInertiaWeil_gammaL (p := p) hp2
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hmem : oddInertiaWeil (p := p) * oddInertiaWeil ∈ weilK (p := p) :=
      (mem_weilK_iff _).mpr (epsW_oddInertiaWeil_sq hp2)
  have hw : wildC (oddInertiaWeil (p := p) * oddInertiaWeil) = 1 := by
    rw [wildC, dite_eq_left hmem]
    have hcs : conjS oddInertiaWeil (⟨oddInertiaWeil * oddInertiaWeil, hmem⟩ : weilK (p := p)) =
        ⟨oddInertiaWeil * oddInertiaWeil, hmem⟩ :=
      Subtype.ext
          (by change oddInertiaWeil⁻¹ * (oddInertiaWeil * oddInertiaWeil) * oddInertiaWeil =
          oddInertiaWeil * oddInertiaWeil; group)
    rw [thetaW, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, hcs, mul_inv_cancel,
      toAdd_one, AddChar.map_zero_eq_one]
  have hg : ((oddInertiaWeil (p := p) * oddInertiaWeil : weilGroup p) : G) gammaL = -gammaL := by
    change ((oddInertiaWeil (p := p) : weilGroup p) : G)
        (((oddInertiaWeil (p := p) : weilGroup p) : G) gammaL) = _
    rw [hse, map_mul, map_mul, LocalParameters.map_sign he, oddInertiaWeil_i hp2, hse]
    have : e * sqrtNegOne * (e * sqrtNegOne * gammaL (p := p)) = (e * e) * sqrtNegOne ^ 2 *
        gammaL := by
      ring
    rw [this, he2, sqrtNegOne_sq]; ring
  have hne : -gammaL (p := p) ≠ gammaL := fun h =>
    gammaL_ne_zero hp2 (by linear_combination -h / 2)
  have hdeg : frobDegree (oddInertiaWeil (p := p) * oddInertiaWeil) = 0 := by
    rw [frobDegree_mul, oddInertiaWeil_deg]; rfl
  rw [thetaC, hw, psiC, ite_eq_right (by rw [hg]; exact hne), chiC, hdeg, mul_zero, zpow_zero]
  norm_num

/-! ### Finiteness of the values -/

/-- The finite set of values of `θ`. -/
noncomputable def thetaValues : Set ℂ :=
  (fun t : ℂ × ℂ × ℂ => t.1 * t.2.1 * t.2.2) ''
    ((insert 0 (Set.range (expAddChar (p := p)))) ×ˢ ({1, -1} : Set ℂ) ×ˢ
      ({1, Complex.I, -1, -Complex.I} : Set ℂ))

lemma thetaValues_finite : (thetaValues (p := p)).Finite :=
  Set.Finite.image _ (((Set.finite_range _).insert 0).prod
    ((Set.toFinite _).prod (Set.toFinite _)))

lemma thetaC_mem (g : weilGroup p) : thetaC g ∈ thetaValues (p := p) := by
  refine ⟨(wildC g, psiC g, chiC g), ⟨?_, ?_, I_zpow_mem _⟩, rfl⟩
  · unfold wildC; split_ifs
    · exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
    · exact Set.mem_insert _ _
  · unfold psiC; split_ifs <;> simp

lemma indEntry_mem (g : weilGroup p) :
    indEntry epsW thetaC g ∈ insert 0 (thetaValues (p := p)) := by
  unfold indEntry; split_ifs
  · exact Set.mem_insert_of_mem _ (thetaC_mem g)
  · exact Set.mem_insert _ _

/-! ### The parameter -/

/-- `ρ = Ind θ` to the matrices. -/
noncomputable def rhoMat (hp2 : p ≠ 2) : weilGroup p →* Matrix (Fin 2) (Fin 2) ℂ :=
  indMatHom (ε := epsW) (s := oddInertiaWeil) (f := thetaC) (oddInertiaWeil_epsW hp2) thetaC_one
    (fun _g _h hg hh => thetaC_mul hp2 hg hh)

/-- `ρ = Ind θ`. -/
noncomputable def rhoW (hp2 : p ≠ 2) : weilGroup p →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (rhoMat hp2).toHomUnits

lemma rhoW_val (hp2 : p ≠ 2) (w : weilGroup p) :
    ((rhoW hp2 w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      indMat epsW oddInertiaWeil thetaC w := rfl

lemma rhoW_range_finite (hp2 : p ≠ 2) : (Set.range (rhoW (p := p) hp2)).Finite := by
  refine ((finite_matrices_of_entries (Set.Finite.insert 0 (thetaValues_finite (p := p)))).preimage
    (Function.Injective.injOn (fun a b h => Units.ext h))).subset ?_
  rintro _ ⟨w, rfl⟩
  change ∀ i j, (indMat epsW oddInertiaWeil thetaC w) i j ∈ insert 0 (thetaValues (p := p))
  intro i j
  rw [indMat]
  fin_cases i <;> fin_cases j <;> exact indEntry_mem _

/-- The finite set of elements whose stabilizer gives continuity. -/
noncomputable def contSet : Set 𝕃 :=
  {zetaP (p := p), gammaL (p := p), sqrtNegOne (p := p)} ∪ Set.range
      (fun c : ZMod p => kumRoot (kummerUnit c))

instance : Finite (contSet (p := p)) := by
  unfold contSet
  exact Finite.Set.finite_union _ _

noncomputable instance :
    FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (contSet (p := p))) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

/-- The open subgroup fixing `ζ`, `γ`, `i` and the roots `u_c^{1/p}`. -/
noncomputable def stabSubgroup : OpenSubgroup G :=
  ⟨(IntermediateField.adjoin ℚ_[p] (contSet (p := p))).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _⟩

lemma stabSubgroup_fix {σ : G} (h : σ ∈ stabSubgroup (p := p)) {x : 𝕃} (hx : x ∈ contSet (p := p)) :
    σ x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x (IntermediateField.subset_adjoin _ _ hx)

lemma rhoW_trivial (hp2 : p ≠ 2) (w : weilGroup p) (hw : IsPadicInertia (w : G))
    (hU : (w : G) ∈ stabSubgroup (p := p)) : rhoW hp2 w = 1 := by
  have hζ : (w : G) zetaP = zetaP := stabSubgroup_fix hU (by simp [contSet])
  have hγ : (w : G) gammaL = gammaL := stabSubgroup_fix hU (by simp [contSet])
  have hω : omegaG (w : G) = 1 := omega_of_fix_zeta hζ
  have he : epsW w = 1 := by
    change (quadraticChar (ZMod p)).toUnitHom (omegaG (w : G)) = 1
    rw [hω, map_one]
  have hWK : w ∈ weilK (p := p) := (mem_weilK_iff w).mpr he
  have hWMK : (⟨w, hWK⟩ : weilK (p := p)) ∈ weilM (p := p) := hω
  have hθ : Multiplicative.toAdd (thetaW oddInertiaWeil ⟨w, hWK⟩) = 0 := by
    rw [thetaW_apply oddInertiaWeil _ hWMK]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : ∀ c : ZMod p, kummerChar (kummerUnit c) (w : G) = 0 := fun c =>
      (kummerChar_eq_zero_iff (kummerUnit_ne_zero c) (kummerUnit_fix hζ c)).mpr
          (stabSubgroup_fix hU (Or.inr ⟨c, rfl⟩))
    change _ * kummerChar _ (w : G) - _ * kummerChar _ (w : G) = 0
    rw [h0, h0, mul_zero, mul_zero, sub_zero]
  have hdeg := frobDegree_of_isPadicInertia hw
  have ht : thetaC w = 1 := by
    rw [thetaC, wildC, dite_eq_left hWK, hθ, AddChar.map_zero_eq_one, psiC, ite_eq_left hγ, chiC,
      hdeg, mul_zero, zpow_zero]; norm_num
  have ht' : thetaC (oddInertiaWeil⁻¹ * w * oddInertiaWeil) = 1 := by
    have := thetaC_conj hp2 he; rwa [ht, mul_one] at this
  have h1 : epsW (w * oddInertiaWeil) = -1 := by rw [map_mul, he, oddInertiaWeil_epsW hp2, one_mul]
  have h2 : epsW (oddInertiaWeil⁻¹ * w) = -1 := by
    rw [map_mul, map_inv, he, oddInertiaWeil_epsW hp2, mul_one]; rfl
  have h3 : epsW (oddInertiaWeil⁻¹ * w * oddInertiaWeil) = 1 := by
    rw [map_mul, map_mul, map_inv, he, oddInertiaWeil_epsW hp2]; rfl
  apply Units.ext
  rw [rhoW_val, Units.val_one, indMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [indEntry, he, h1, h2, h3, ht, ht']

/-- The parameter at `p ≥ 5`. -/
noncomputable def rhoFive (hp2 : p ≠ 2) : PadicLocalParameter p 2 :=
  PadicLocalParameter.ofFinite (rhoW hp2) (rhoW_range_finite hp2) stabSubgroup (rhoW_trivial hp2)

/-- **A parameter with trivial symmetric square at every prime `p ≥ 5`.** -/
theorem isSqTrivialParameter_rhoFive (hp5 : 5 ≤ p) :
    IsSqTrivialParameter (rhoFive (p := p) (by omega)) := by
  have hp2 : p ≠ 2 := by omega
  have hs := oddInertia_eps (p := p) hp2
  have hdet : ∀ w : weilGroup p, Matrix.det ((((rhoFive (p := p) hp2).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun w =>
    indMat_det (oddInertiaWeil_epsW hp2) thetaC_one (fun g h hg hh => thetaC_mul hp2 hg hh)
      (fun g hg => thetaC_conj hp2 hg) (thetaC_oddInertiaWeil_sq hp2) w
  -- the inertia element `a`
  obtain ⟨σ, hσ, hσζ, hσβ⟩ := exists_inertia_moving_beta (p := p) hp5 (s := oddInertiaWeil) hs
  set aW : weilGroup p := ⟨σ, inertia_mem_weil hσ⟩
  have hω : omegaG (aW : G) = 1 := omega_of_fix_zeta hσζ
  have he : epsW aW = 1 := by
    change (quadraticChar (ZMod p)).toUnitHom (omegaG (aW : G)) = 1
    rw [hω, map_one]
  have hWK : aW ∈ weilK (p := p) := (mem_weilK_iff aW).mpr he
  have hWMK : (⟨aW, hWK⟩ : weilK (p := p)) ∈ weilM (p := p) := hω
  have hθ : Multiplicative.toAdd (thetaW oddInertiaWeil ⟨aW, hWK⟩) ≠ 0 := by
    rw [thetaW_eq_kummerChar oddInertiaWeil _ hWMK]
    intro h
    exact hσβ
        ((kummerChar_eq_zero_iff (belP_ne_zero oddInertiaWeil) (belP_fix hσζ oddInertiaWeil)).mp h)
  have hdeg : frobDegree aW = 0 := frobDegree_of_isPadicInertia hσ
  have hval : thetaC aW = expAddChar (Multiplicative.toAdd (thetaW oddInertiaWeil ⟨aW, hWK⟩)) * psiC
      aW := by
    rw [thetaC, wildC, dite_eq_left hWK, chiC, hdeg, mul_zero, zpow_zero, mul_one]
  have hψ : psiC aW * psiC aW = 1 := by unfold psiC; split_ifs <;> norm_num
  have hsq : (thetaC aW) ^ 2 ≠ 1 := by
    rw [hval, mul_pow, sq (psiC aW), hψ, mul_one, sq, ← AddChar.map_add_eq_mul]
    intro h
    rw [expAddChar_eq_one_iff] at h
    apply hθ
    have h2 : (2 : ZMod p) * Multiplicative.toAdd (thetaW oddInertiaWeil ⟨aW, hWK⟩) = 0 := by
      rw [two_mul]; exact h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact h3
  have ha := thetaC_conj hp2 he
  refine isSqTrivialParameter_of_inertia (rhoFive hp2) hdet aW oddInertiaWeil hσ oddInertia_inertia
      (thetaC aW) (-1)
    hsq (by norm_num) ?_ ?_
  · change indMat epsW oddInertiaWeil thetaC aW = _
    have h1 : epsW (aW * oddInertiaWeil) = -1 := by
      rw [map_mul, he, oddInertiaWeil_epsW hp2, one_mul]
    have h2 : epsW (oddInertiaWeil⁻¹ * aW) = -1 := by
      rw [map_mul, map_inv, he, oddInertiaWeil_epsW hp2, mul_one]; rfl
    have h3 : epsW (oddInertiaWeil⁻¹ * aW * oddInertiaWeil) = 1 := by
      rw [map_mul, map_mul, map_inv, he, oddInertiaWeil_epsW hp2]; rfl
    have h4 : thetaC (oddInertiaWeil⁻¹ * aW * oddInertiaWeil) = (thetaC aW)⁻¹ :=
        eq_inv_of_mul_eq_one_left ha
    rw [indMat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [indEntry, he, h1, h2, h3, h4]
  · change indMat epsW oddInertiaWeil thetaC oddInertiaWeil = _
    have h1 : epsW (oddInertiaWeil⁻¹ * oddInertiaWeil : weilGroup p) = 1 := by
      rw [inv_mul_cancel, map_one]
    have h2 : epsW (oddInertiaWeil⁻¹ * oddInertiaWeil * oddInertiaWeil : weilGroup p) = -1 := by
      rw [inv_mul_cancel, one_mul, oddInertiaWeil_epsW hp2]
    rw [indMat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [indEntry, oddInertiaWeil_epsW hp2, epsW_oddInertiaWeil_sq hp2, thetaC_oddInertiaWeil_sq
          hp2,
        thetaC_one]

/-- **Existence at every prime `p ≥ 5`** of a parameter with trivial symmetric square. -/
theorem sqTrivialParameter_exists_of_five_le (hp5 : 5 ≤ p) :
    ∃ ρ : PadicLocalParameter p 2, IsSqTrivialParameter ρ :=
  ⟨_, isSqTrivialParameter_rhoFive hp5⟩


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
