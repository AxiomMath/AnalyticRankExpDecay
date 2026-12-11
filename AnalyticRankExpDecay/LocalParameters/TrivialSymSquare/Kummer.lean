module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Cyclo
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Kummer characters over `ℚ_p(ζ_p)`

For `x ∈ ℚ̄_p` and `g` in the Galois group fixing `ζ` and `x`, the Kummer character is
`kummerChar x g = dlog(g(x^{1/p}) / x^{1/p}) ∈ ℤ/p`, with `dlog : μ_p → ℤ/p` the discrete logarithm
with respect to `ζ` and `x^{1/p}` a chosen `p`-th root.

## Main results

* `dlogP`, `kumRoot`, `kummerChar`: the discrete logarithm, the chosen root and the Kummer
  character.
* `dlogP_galois`: `σ` acts on `μ_p` through `ω(σ)`.
* `kummerChar_mul`, `kummerChar_mul_elem`, `kummerChar_pow_elem`: `kummerChar` is additive in `g`
  and in `x`.
* `kummerChar_conj`: `kummerChar x (q⁻¹ g q) = ω(q)⁻¹ · kummerChar (q x) g`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

/-! ### The discrete logarithm -/

open Classical in
/-- The discrete logarithm on `μ_p` with respect to `ζ`. -/
noncomputable def dlogP (x : 𝕃) : ZMod p :=
  if h : ∃ i : ℕ, i < p ∧ zetaP (p := p) ^ i = x then (h.choose : ZMod p) else 0

lemma zetaP_pow_dlogP {x : 𝕃} (hx : x ^ p = 1) : zetaP (p := p) ^ (dlogP x).val = x := by
  have h : ∃ i : ℕ, i < p ∧ zetaP (p := p) ^ i = x := zetaP_prim.eq_pow_of_pow_eq_one hx
  rw [dlogP, dite_eq_left h, ZMod.val_natCast, Nat.mod_eq_of_lt h.choose_spec.1]
  exact h.choose_spec.2

lemma dlogP_zetaP_pow (a : ZMod p) : dlogP (zetaP (p := p) ^ a.val) = a := by
  have hx : (zetaP (p := p) ^ a.val) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zetaP_pow_p, one_pow]
  have h := zetaP_pow_dlogP hx
  apply ZMod.val_injective
  exact (zetaP_prim (p := p)).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h

lemma dlogP_mul {x y : 𝕃} (hx : x ^ p = 1) (hy : y ^ p = 1) :
    dlogP (x * y) = dlogP x + dlogP y := by
  have h : x * y = zetaP (p := p) ^ (dlogP x + dlogP y).val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ zetaP_pow_p, pow_add, zetaP_pow_dlogP hx,
      zetaP_pow_dlogP hy]
  rw [h, dlogP_zetaP_pow]

lemma dlogP_one : dlogP (1 : 𝕃) = 0 := by
  have := dlogP_zetaP_pow (p := p) 0
  rwa [ZMod.val_zero, pow_zero] at this

lemma dlogP_eq_zero_iff {x : 𝕃} (hx : x ^ p = 1) : dlogP x = 0 ↔ x = 1 := by
  constructor
  · intro h; rw [← zetaP_pow_dlogP hx, h, ZMod.val_zero, pow_zero]
  · rintro rfl; exact dlogP_one

lemma dlogP_pow {x : 𝕃} (hx : x ^ p = 1) (n : ℕ) : dlogP (x ^ n) = n * dlogP x := by
  induction n with
  | zero => simp [dlogP_one]
  | succ n ih =>
    have hxn : (x ^ n) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [pow_succ, dlogP_mul hxn hx, ih]; push_cast; ring

/-- `σ` acts on `μ_p` by `ω(σ)`. -/
lemma dlogP_galois (σ : G) {x : 𝕃} (hx : x ^ p = 1) :
    dlogP (σ x) = ((omegaG σ : (ZMod p)ˣ) : ZMod p) * dlogP x := by
  have h : σ x = zetaP (p := p) ^ (((omegaG σ : (ZMod p)ˣ) : ZMod p) * dlogP x).val := by
    conv_lhs => rw [← zetaP_pow_dlogP hx]
    rw [map_pow, omegaG_spec, zetaP_pow_zmod]
  rw [h, dlogP_zetaP_pow]

lemma fix_of_pow_eq_one {σ : G} (hσ : σ zetaP = zetaP (p := p)) {t : 𝕃} (ht : t ^ p = 1) :
    σ t = t := by
  rw [← zetaP_pow_dlogP ht, map_pow, hσ]

/-! ### Kummer characters -/

lemma exists_kumRoot (x : 𝕃) : ∃ y : 𝕃, y ^ p = x := IsAlgClosed.exists_pow_nat_eq x hp.out.pos

/-- A chosen `p`-th root. -/
noncomputable def kumRoot (x : 𝕃) : 𝕃 := (exists_kumRoot (p := p) x).choose

lemma kumRoot_pow (x : 𝕃) : kumRoot (p := p) x ^ p = x := (exists_kumRoot x).choose_spec

lemma ne_zero_of_pow {x y : 𝕃} (hy : y ^ p = x) (hx : x ≠ 0) : y ≠ 0 := by
  rintro rfl; rw [zero_pow hp.out.ne_zero] at hy; exact hx hy.symm

lemma kumRoot_ne_zero {x : 𝕃} (hx : x ≠ 0) : kumRoot (p := p) x ≠ 0 :=
  ne_zero_of_pow (kumRoot_pow x) hx

/-- The Kummer character `g ↦ dlog(g(x^{1/p})/x^{1/p})`. -/
noncomputable def kummerChar (x : 𝕃) (g : G) : ZMod p := dlogP (g (kumRoot x) / kumRoot x)

lemma ratio_pow {x y : 𝕃} (hy : y ^ p = x) (hx : x ≠ 0) {g : G} (hgx : g x = x) :
    (g y / y) ^ p = 1 := by
  rw [div_pow, ← map_pow, hy, hgx, div_self hx]

lemma ratio_eq {x y : 𝕃} (hy : y ^ p = x) (hx : x ≠ 0) {g : G} (hgζ : g zetaP = zetaP (p := p)) :
    g y / y = g (kumRoot x) / kumRoot x := by
  set r := kumRoot (p := p) x
  have hr0 : r ≠ 0 := kumRoot_ne_zero hx
  have hy0 : y ≠ 0 := ne_zero_of_pow hy hx
  have ht : (y / r) ^ p = 1 := by rw [div_pow, hy, kumRoot_pow, div_self hx]
  have hgt := fix_of_pow_eq_one hgζ ht
  have : g y = (y / r) * g r := by
    rw [← hgt, ← map_mul, div_mul_cancel₀ _ hr0]
  rw [this]; field_simp

lemma kummerChar_eq {x y : 𝕃} (hy : y ^ p = x) (hx : x ≠ 0) {g : G}
    (hgζ : g zetaP = zetaP (p := p)) :
    kummerChar x g = dlogP (g y / y) := by
  rw [kummerChar, ratio_eq hy hx hgζ]

lemma kummerChar_mul {x : 𝕃} (hx : x ≠ 0) {g h : G} (hgζ : g zetaP = zetaP (p := p))
    (hgx : g x = x) (hhx : h x = x) : kummerChar x (g * h) = kummerChar x g + kummerChar x h := by
  have hr0 : kumRoot (p := p) x ≠ 0 := kumRoot_ne_zero hx
  have ht := ratio_pow (kumRoot_pow x) hx hhx
  have hgt := fix_of_pow_eq_one hgζ ht
  have hgr := ratio_pow (kumRoot_pow x) hx hgx
  have : (g * h) (kumRoot x) / kumRoot x =
      (h (kumRoot x) / kumRoot x) * (g (kumRoot x) / kumRoot x) := by
    rw [AlgEquiv.mul_apply]
    have e : h (kumRoot x) = (h (kumRoot x) / kumRoot x) * kumRoot (p := p) x := by
      rw [div_mul_cancel₀ _ hr0]
    conv_lhs => rw [e, map_mul, hgt]
    field_simp
  rw [kummerChar, this, dlogP_mul ht hgr, add_comm]; rfl

lemma kummerChar_mul_elem {x y : 𝕃} (hx : x ≠ 0) (hy : y ≠ 0) {g : G}
    (hgζ : g zetaP = zetaP (p := p)) (hgx : g x = x) (hgy : g y = y) :
    kummerChar (x * y) g = kummerChar x g + kummerChar y g := by
  have hroot : (kumRoot (p := p) x * kumRoot y) ^ p = x * y := by
    rw [mul_pow, kumRoot_pow, kumRoot_pow]
  rw [kummerChar_eq hroot (mul_ne_zero hx hy) hgζ, map_mul,
    mul_div_mul_comm, dlogP_mul (ratio_pow (kumRoot_pow x) hx hgx)
      (ratio_pow (kumRoot_pow y) hy hgy)]
  rfl

lemma kummerChar_pow_elem {x : 𝕃} (hx : x ≠ 0) {g : G} (hgζ : g zetaP = zetaP (p := p))
    (hgx : g x = x) (n : ℕ) : kummerChar (x ^ n) g = n * kummerChar x g := by
  have hroot : (kumRoot (p := p) x ^ n) ^ p = x ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, kumRoot_pow]
  rw [kummerChar_eq hroot (pow_ne_zero _ hx) hgζ, map_pow, ← div_pow,
    dlogP_pow (ratio_pow (kumRoot_pow x) hx hgx)]
  rfl

/-- `kummerChar x (q⁻¹ g q) = ω(q)⁻¹ · kummerChar (q x) g`. -/
lemma kummerChar_conj {x : 𝕃} (hx : x ≠ 0) (q : G) {g : G} (hgζ : g zetaP = zetaP (p := p))
    (hgx : g (q x) = q x) :
    kummerChar x (q⁻¹ * g * q) = (((omegaG q)⁻¹ : (ZMod p)ˣ) : ZMod p) * kummerChar (q x) g := by
  set r := kumRoot (p := p) x
  have hr0 : r ≠ 0 := kumRoot_ne_zero hx
  have hqx : q x ≠ 0 := by rwa [_root_.map_ne_zero]
  have hqr : (q r) ^ p = q x := by rw [← map_pow, kumRoot_pow]
  have hqr0 : q r ≠ 0 := by rwa [_root_.map_ne_zero]
  set t := g (q r) / q r
  have ht : t ^ p = 1 := ratio_pow hqr hqx hgx
  have hkt : kummerChar (q x) g = dlogP t := kummerChar_eq hqr hqx hgζ
  have key : (q⁻¹ * g * q) r / r = q⁻¹ t := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have e : g (q r) = t * q r := by rw [div_mul_cancel₀ _ hqr0]
    conv_lhs => rw [e, map_mul, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    field_simp
  rw [kummerChar, key, dlogP_galois _ ht, hkt, map_inv]

lemma kummerChar_eq_zero_iff {x : 𝕃} (hx : x ≠ 0) {g : G} (hgx : g x = x) :
    kummerChar x g = 0 ↔ g (kumRoot x) = kumRoot x := by
  rw [kummerChar, dlogP_eq_zero_iff (ratio_pow (kumRoot_pow x) hx hgx),
    div_eq_one_iff_eq (kumRoot_ne_zero hx)]


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
