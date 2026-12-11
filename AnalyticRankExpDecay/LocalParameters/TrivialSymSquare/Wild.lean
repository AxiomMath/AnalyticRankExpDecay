module

public import Mathlib.GroupTheory.Transfer

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Kummer

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The wild anti-invariant character (`p ≥ 5`)

On `W_K = ker ε` (`K = ℚ_p(√p*)`), with `W_M = ker ω ≤ W_K` (`M = ℚ_p(ζ)`), let
`κ = kummerChar u : W_M → ℤ/p` with `u = 1 + (ζ - 1)^k`, and
`θ_w = transfer(κ) - transfer(κ) ∘ conj_s : W_K → ℤ/p`, anti-invariant under conjugation by `s`
by construction. On `a ∈ W_M` the transfer is a product over the cosets (`transfer_of_normal`),
so `θ_w(a) = kummerChar B a` with `B = ∏_{q ∈ W_K/W_M} u_{c_q}^{c_q⁻¹} u_{ω(s)c_q}^{-(ω(s)c_q)⁻¹}`,
`u_c = 1 + (ζ^c - 1)^k`, `c_q = ω(q)`.

## Main results

* `transfer_of_normal`: the transfer at an element of a normal subgroup.
* `thetaW`: the wild character `θ_w`.
* `thetaW_apply`: `θ_w` at an element of `W_M`.
* `belP`: the Kummer element `B`.
* `thetaW_eq_kummerChar`: `θ_w(a) = kummerChar B a` for `a ∈ W_M`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

/-! ### The transfer for a normal subgroup -/

section TransferNormal

variable {Γ : Type*} [Group Γ] {H : Subgroup Γ} [H.Normal] [H.FiniteIndex] {A : Type*} [CommGroup A]

omit [H.FiniteIndex] in
lemma smul_quotient_of_mem {a : Γ} (ha : a ∈ H) (x : Γ ⧸ H) : a • x = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change ((a * g : Γ) : Γ ⧸ H) = g
    rw [QuotientGroup.eq]
    have : (a * g)⁻¹ * g = g⁻¹ * a⁻¹ * g := by group
    rw [this]
    exact ‹H.Normal›.conj_mem _ (H.inv_mem ha) g⁻¹ |> fun h => by simpa using h

/-- The transfer at an element of a normal subgroup: `∏_{q ∈ Γ/H} φ(q⁻¹ a q)`. -/
theorem transfer_of_normal (φ : H →* A) [Fintype (Γ ⧸ H)] {a : Γ} (ha : a ∈ H) :
    φ.transfer a = ∏ q : Γ ⧸ H, φ ⟨q.out⁻¹ * a * q.out, by
      have := ‹H.Normal›.conj_mem a ha q.out⁻¹
      simpa using this⟩ := by
  classical
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers a) (Γ ⧸ H))) :=
    Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  have hfix : ∀ x : Γ ⧸ H, ∀ z : Subgroup.zpowers a, z • x = x := by
    rintro x ⟨z, n, rfl⟩
    change (a ^ n) • x = x
    exact smul_quotient_of_mem (H.zpow_mem ha n) x
  have horb : ∀ x y : Γ ⧸ H, MulAction.orbitRel (Subgroup.zpowers a) (Γ ⧸ H) x y → x = y := by
    rintro x y ⟨z, rfl⟩
    exact (hfix y z)
  have hper : ∀ x : Γ ⧸ H, Function.minimalPeriod (a • ·) x = 1 := fun x =>
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (smul_quotient_of_mem ha x)
  refine Fintype.prod_bijective (fun x : Γ ⧸ H => (Quotient.mk _ x :
      Quotient (MulAction.orbitRel (Subgroup.zpowers a) (Γ ⧸ H)))) ⟨fun x y h => ?_, fun q => ?_⟩
    _ _ (fun x => ?_) |>.symm
  · exact horb _ _ (Quotient.exact h)
  · exact ⟨q.out, Quotient.out_eq q⟩
  · have hx : (Quotient.mk _ x : Quotient (MulAction.orbitRel (Subgroup.zpowers a) (Γ ⧸ H))).out
        = x := horb _ _ (Quotient.mk_out x)
    congr 2
    rw [hx, hper, pow_one]


end TransferNormal

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

/-! ### The groups -/

/-- `ε` on the Weil group. -/
noncomputable def epsW : weilGroup p →* ℤˣ := epsG.comp (weilGroup p).subtype

/-- `ω` on the Weil group. -/
noncomputable def omegaW : weilGroup p →* (ZMod p)ˣ := omegaG.comp (weilGroup p).subtype

/-- `W_K = ker ε`. -/
noncomputable def weilK : Subgroup (weilGroup p) := (epsW (p := p)).ker

/-- `W_M = ker ω`, as a subgroup of `W_K`. -/
noncomputable def weilM : Subgroup (weilK (p := p)) :=
    ((omegaW (p := p)).comp (weilK (p := p)).subtype).ker

instance : (weilM (p := p)).Normal := MonoidHom.normal_ker _

instance : (weilM (p := p)).FiniteIndex := Subgroup.finiteIndex_ker _

noncomputable instance : Fintype (weilK (p := p) ⧸ weilM (p := p)) :=
  Subgroup.fintypeQuotientOfFiniteIndex

lemma fix_zeta_of_omega {σ : G} (h : omegaG σ = 1) : σ zetaP = zetaP (p := p) := by
  rw [omegaG_spec, h, Units.val_one, ZMod.val_one, pow_one]

lemma omega_of_fix_zeta {σ : G} (h : σ zetaP = zetaP (p := p)) : omegaG σ = 1 := by
  have : σ zetaP = (1 : G) zetaP := by rw [h]; rfl
  rw [omegaG_eq_of_apply this, map_one]

/-! ### The elements `u_c` -/

/-- `k = (p + 1)/2`. -/
def halfUp (p : ℕ) : ℕ := (p + 1) / 2

/-- `u_c = 1 + (ζ^c - 1)^k`. -/
noncomputable def kummerUnit (c : ZMod p) : 𝕃 := 1 + (zetaP (p := p) ^ c.val - 1) ^ halfUp p

lemma galois_kummerUnit (σ : G) (c : ZMod p) :
    σ (kummerUnit c) = kummerUnit (((omegaG σ : (ZMod p)ˣ) : ZMod p) * c) := by
  rw [kummerUnit, kummerUnit, map_add, map_one, map_pow, map_sub, map_one, map_pow, omegaG_spec,
      zetaP_pow_zmod]

lemma kummerUnit_fix {σ : G} (hσ : σ zetaP = zetaP (p := p)) (c : ZMod p) : σ (kummerUnit c) =
    kummerUnit c := by
  rw [galois_kummerUnit, omega_of_fix_zeta hσ, Units.val_one, one_mul]

lemma halfUp_pos : 0 < halfUp p := by have := hp.out.two_le; unfold halfUp; omega

lemma spectralMulAlgNorm_uniformizer_lt_one : spectralMulAlgNorm ℚ_[p] 𝕃 (uniformizer (p := p)) <
    1 := by
  have hr := spectralMulAlgNorm_uniformizer_pow (p := p)
  have h0 := apply_nonneg (spectralMulAlgNorm ℚ_[p] 𝕃) (uniformizer (p := p))
  by_contra hge
  push Not at hge
  have : (1 : ℝ) ≤ spectralMulAlgNorm ℚ_[p] 𝕃 (uniformizer (p := p)) ^ (p - 1) := one_le_pow₀ hge
  rw [hr] at this
  have := inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  linarith

lemma spectralMulAlgNorm_zetaP_pow_sub_one_le (m : ℕ) :
    spectralMulAlgNorm ℚ_[p] 𝕃 (zetaP (p := p) ^ m - 1) ≤
      spectralMulAlgNorm ℚ_[p] 𝕃 (uniformizer (p := p)) := by
  rw [← neg_sub, spectralMulAlgNorm_neg, uniformizer, ← neg_sub (1 : 𝕃) (zetaP (p := p)),
      spectralMulAlgNorm_neg]
  exact spectralMulAlgNorm_one_sub_pow_le spectralMulAlgNorm_zetaP_le m

lemma kummerUnit_ne_zero (c : ZMod p) : kummerUnit (p := p) c ≠ 0 := by
  intro h
  have hy : (zetaP (p := p) ^ c.val - 1) ^ halfUp p = -1 := by
    rw [kummerUnit] at h; linear_combination h
  have h1 := congrArg (spectralMulAlgNorm ℚ_[p] 𝕃) hy
  rw [map_pow, map_neg_eq_map, map_one] at h1
  have h2 := (spectralMulAlgNorm_zetaP_pow_sub_one_le (p := p) c.val).trans_lt
      (spectralMulAlgNorm_uniformizer_lt_one (p := p))
  have h3 := pow_lt_one₀ (apply_nonneg _ _) h2 (halfUp_pos (p := p)).ne'
  linarith

/-! ### The Kummer character `κ` on `W_M` and the wild character -/

/-- `κ = kummerChar u` on `W_M`, `u = u_1`. -/
noncomputable def kappaM : weilM (p := p) →* Multiplicative (ZMod p) where
  toFun g :=
      Multiplicative.ofAdd (kummerChar (kummerUnit 1) (((g : weilK (p := p)) : weilGroup p) : G))
  map_one' := by
    simp only [OneMemClass.coe_one, kummerChar, AlgEquiv.one_apply]
    rw [div_self (kumRoot_ne_zero (kummerUnit_ne_zero 1)), dlogP_one]; rfl
  map_mul' g h := by
    have hg : (((g : weilK (p := p)) : weilGroup p) : G) zetaP = zetaP := fix_zeta_of_omega g.2
    have hh : (((h : weilK (p := p)) : weilGroup p) : G) zetaP = zetaP := fix_zeta_of_omega h.2
    change Multiplicative.ofAdd
        (kummerChar (kummerUnit 1) ((((g : weilK (p := p)) : weilGroup p) : G) *
      (((h : weilK (p := p)) : weilGroup p) : G))) = _
    rw [kummerChar_mul (kummerUnit_ne_zero 1) hg (kummerUnit_fix hg 1) (kummerUnit_fix hh 1)]; rfl

/-- The transfer `W_K → ℤ/p` of `κ`. -/
noncomputable def thetaW0 : weilK (p := p) →* Multiplicative (ZMod p) := (kappaM (p := p)).transfer

/-- Conjugation by `s` on `W_K`. -/
noncomputable def conjS (s : weilGroup p) : weilK (p := p) →* weilK (p := p) where
  toFun g := ⟨s⁻¹ * g * s, by
    change epsW _ = 1
    rw [map_mul, map_mul, map_inv, show epsW (g : weilGroup p) = 1 from g.2, mul_one,
      inv_mul_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

/-- `θ_w = θ_{w,0} - θ_{w,0} ∘ conj_s`. -/
noncomputable def thetaW (s : weilGroup p) : weilK (p := p) →* Multiplicative (ZMod p) :=
  thetaW0 * (thetaW0.comp (conjS s))⁻¹

lemma kummerChar_kummerUnit_conj (r : G) {a : G} (ha : a zetaP = zetaP (p := p)) :
    kummerChar (kummerUnit 1) (r⁻¹ * a * r) =
      (((omegaG r)⁻¹ : (ZMod p)ˣ) : ZMod p) * kummerChar
          (kummerUnit ((omegaG r : (ZMod p)ˣ) : ZMod p)) a := by
  rw [kummerChar_conj (kummerUnit_ne_zero 1) _ ha
      (by rw [galois_kummerUnit]; exact kummerUnit_fix ha _), galois_kummerUnit, mul_one]

/-- `c_q = ω(q)` for a coset `q ∈ W_K/W_M`. -/
noncomputable def cosetUnit (q : weilK (p := p) ⧸ weilM (p := p)) : (ZMod p)ˣ :=
  omegaG (((q.out : weilK (p := p)) : weilGroup p) : G)

/-- **The wild character at an element of `W_M`.** -/
theorem thetaW_apply (s : weilGroup p) (a : weilK (p := p)) (ha : a ∈ weilM (p := p)) :
    Multiplicative.toAdd (thetaW s a) =
      ∑ q : weilK (p := p) ⧸ weilM (p := p),
        ((((cosetUnit q)⁻¹ : (ZMod p)ˣ) : ZMod p) * kummerChar
            (kummerUnit ((cosetUnit q : (ZMod p)ˣ) : ZMod p))
            (((a : weilK (p := p)) : weilGroup p) : G) -
          (((omegaG (s : G) * cosetUnit q)⁻¹ : (ZMod p)ˣ) : ZMod p) *
            kummerChar (kummerUnit ((omegaG (s : G) * cosetUnit q : (ZMod p)ˣ) : ZMod p))
              (((a : weilK (p := p)) : weilGroup p) : G)) := by
  have haζ : (((a : weilK (p := p)) : weilGroup p) : G) zetaP = zetaP := fix_zeta_of_omega ha
  have hca : conjS s a ∈ weilM (p := p) := by
    change omegaG ((s : G)⁻¹ * _ * (s : G)) = 1
    rw [map_mul, map_mul, map_inv, show omegaG (((a : weilK (p := p)) : weilGroup p) : G) = 1 from
        ha,
      mul_one, inv_mul_cancel]
  rw [thetaW, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, toAdd_mul,
    toAdd_inv, ← sub_eq_add_neg, thetaW0, transfer_of_normal _ ha, transfer_of_normal _ hca,
    toAdd_prod, toAdd_prod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  · change kummerChar (kummerUnit 1) ((((q.out : weilK (p := p)) : weilGroup p) : G)⁻¹ *
      (((a : weilK (p := p)) : weilGroup p) : G) * (((q.out : weilK (p := p)) : weilGroup p) : G)) =
          _
    rw [kummerChar_kummerUnit_conj _ haζ]; rfl
  · change kummerChar (kummerUnit 1) ((((q.out : weilK (p := p)) : weilGroup p) : G)⁻¹ *
      ((s : G)⁻¹ * (((a : weilK (p := p)) : weilGroup p) : G) * (s : G)) *
        (((q.out : weilK (p := p)) : weilGroup p) : G)) = _
    have e : (((q.out : weilK (p := p)) : weilGroup p) : G)⁻¹ *
        ((s : G)⁻¹ * (((a : weilK (p := p)) : weilGroup p) : G) * (s : G)) *
        (((q.out : weilK (p := p)) : weilGroup p) : G) =
        ((s : G) * (((q.out : weilK (p := p)) : weilGroup p) : G))⁻¹ *
          (((a : weilK (p := p)) : weilGroup p) : G) *
          ((s : G) * (((q.out : weilK (p := p)) : weilGroup p) : G)) := by group
    rw [e, kummerChar_kummerUnit_conj _ haζ, map_mul]; rfl

lemma kummerChar_prod {ι : Type*} (S : Finset ι) (x : ι → 𝕃) (hx : ∀ i ∈ S, x i ≠ 0) {g : G}
    (hgζ : g zetaP = zetaP (p := p)) (hgx : ∀ i ∈ S, g (x i) = x i) :
    kummerChar (∏ i ∈ S, x i) g = ∑ i ∈ S, kummerChar (x i) g := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, kummerChar, kumRoot]
    have h1 : kumRoot (p := p) (1 : 𝕃) ≠ 0 := kumRoot_ne_zero one_ne_zero
    have hfix : g (kumRoot (1 : 𝕃)) = kumRoot 1 := by
      have := ratio_pow (kumRoot_pow (p := p) (1 : 𝕃)) one_ne_zero (map_one g)
      have hr : (kumRoot (p := p) (1 : 𝕃)) ^ p = 1 := kumRoot_pow 1
      exact fix_of_pow_eq_one hgζ hr
    change dlogP (g (kumRoot 1) / kumRoot 1) = 0
    rw [hfix, div_self h1, dlogP_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hS0 : ∏ i ∈ S, x i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)
    rw [kummerChar_mul_elem (hx a (Finset.mem_insert_self a S)) hS0 hgζ
      (hgx a (Finset.mem_insert_self a S)) (by
        rw [map_prod]; exact Finset.prod_congr rfl fun i hi => hgx i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
        (fun i hi => hgx i (Finset.mem_insert_of_mem hi))]

/-- The exponent `c_q⁻¹`. -/
noncomputable def cosetExpInv (q : weilK (p := p) ⧸ weilM (p := p)) : ℕ :=
    (((cosetUnit q)⁻¹ : (ZMod p)ˣ) : ZMod p).val

/-- The exponent `-(ω(s) c_q)⁻¹`. -/
noncomputable def cosetExpNeg (s : weilGroup p) (q : weilK (p := p) ⧸ weilM (p := p)) : ℕ :=
  (-(((omegaG (s : G) * cosetUnit q)⁻¹ : (ZMod p)ˣ) : ZMod p)).val

/-- `B = ∏_q u_{c_q}^{c_q⁻¹} u_{ω(s) c_q}^{-(ω(s) c_q)⁻¹}`. -/
noncomputable def belP (s : weilGroup p) : 𝕃 :=
  ∏ q : weilK (p := p) ⧸ weilM (p := p),
    (kummerUnit ((cosetUnit q : (ZMod p)ˣ) : ZMod p) ^ cosetExpInv q *
      kummerUnit ((omegaG (s : G) * cosetUnit q : (ZMod p)ˣ) : ZMod p) ^ cosetExpNeg s q)

lemma belP_ne_zero (s : weilGroup p) : belP (p := p) s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _q _ =>
    mul_ne_zero (pow_ne_zero _ (kummerUnit_ne_zero _)) (pow_ne_zero _ (kummerUnit_ne_zero _))

lemma belP_fix {σ : G} (hσ : σ zetaP = zetaP (p := p)) (s : weilGroup p) : σ (belP s) = belP s := by
  rw [belP, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [map_mul, map_pow, map_pow, kummerUnit_fix hσ, kummerUnit_fix hσ]

/-- **`θ_w(a) = kummerChar B a`** for `a ∈ W_M`. -/
theorem thetaW_eq_kummerChar (s : weilGroup p) (a : weilK (p := p)) (ha : a ∈ weilM (p := p)) :
    Multiplicative.toAdd (thetaW s a) = kummerChar (belP s)
        (((a : weilK (p := p)) : weilGroup p) : G) := by
  have haζ : (((a : weilK (p := p)) : weilGroup p) : G) zetaP = zetaP := fix_zeta_of_omega ha
  rw [thetaW_apply s a ha, belP, kummerChar_prod _ _ (fun q _ =>
      mul_ne_zero (pow_ne_zero _ (kummerUnit_ne_zero _)) (pow_ne_zero _ (kummerUnit_ne_zero _))) haζ
    (fun q _ => by rw [map_mul, map_pow, map_pow, kummerUnit_fix haζ, kummerUnit_fix haζ])]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kummerChar_mul_elem (pow_ne_zero _ (kummerUnit_ne_zero _))
      (pow_ne_zero _ (kummerUnit_ne_zero _)) haζ
      (by rw [map_pow, kummerUnit_fix haζ]) (by rw [map_pow, kummerUnit_fix haζ]),
    kummerChar_pow_elem (kummerUnit_ne_zero _) haζ (kummerUnit_fix haζ _), kummerChar_pow_elem
        (kummerUnit_ne_zero _) haζ (kummerUnit_fix haζ _),
    cosetExpInv, cosetExpNeg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
