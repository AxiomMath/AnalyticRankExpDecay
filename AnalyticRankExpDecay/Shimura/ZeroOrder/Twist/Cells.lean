module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Setup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The Bruhat cells of `SL₂(ℤ/p^a)`

Let `B` be the upper-triangular subgroup of `SL₂(ℤ/p^a)` (`x₁₀ = 0`). Every `x` whose lower-left
entry has `p`-adic denominator `p^b` (`x ∈ X_p(b)`) is uniquely

* `γ · [[1, 0], [p^b u, 1]]` with `γ ∈ B` and `u ∈ (ℤ/p^{a-b})ˣ`, if `b ≥ 1` (for `b = a` the
  only `u` is the unit of `ℤ/1`);
* `γ · [[0, -1], [1, 0]] · [[1, d], [0, 1]]` with `γ ∈ B` and `d ∈ ℤ/p^a`, if `b = 0`.

Hence the sum of a left-`B`-invariant function over `X_p(b)` is `|B|` times its sum over these
representatives. This is finite group theory only.

## Main results

* `sum_pCell_pos`: the sum over `X_p(b)`, `1 ≤ b ≤ a`, through the lower unipotent representatives.
* `sum_pCell_zero`: the sum over `X_p(0)`, through the representatives
  `[[0, -1], [1, 0]] · [[1, d], [0, 1]]`.
-/

@[expose] public noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

open Classical in
/-- `|B|`, the number of upper-triangular elements of `SL₂(ℤ/p^a)`. -/
def cardB : ℕ := (Finset.univ.filter (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 0 = 0)).card

private lemma sl_mul_apply {R : Type*} [CommRing R] (x y : SL(2, R)) (i j : Fin 2) :
    (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_det {R : Type*} [CommRing R] (x : SL(2, R)) :
    x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  have h := x.det_coe
  rwa [Matrix.det_fin_two] at h

private lemma isUnit_11_of_10 {R : Type*} [CommRing R] (x : SL(2, R)) (h : x 1 0 = 0) :
    IsUnit (x 1 1) := by
  have h1 := sl_det x
  rw [h, mul_zero, sub_zero] at h1
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1)

section entries

variable {R : Type*} [CommRing R]

@[simp] private lemma lowerUnip_00 (t : R) : lowerUnip t 0 0 = 1 := rfl

@[simp] private lemma lowerUnip_01 (t : R) : lowerUnip t 0 1 = 0 := rfl

@[simp] private lemma lowerUnip_10 (t : R) : lowerUnip t 1 0 = t := rfl

@[simp] private lemma lowerUnip_11 (t : R) : lowerUnip t 1 1 = 1 := rfl

@[simp] private lemma upperUnip_00 (t : R) : upperUnip t 0 0 = 1 := rfl

@[simp] private lemma upperUnip_01 (t : R) : upperUnip t 0 1 = t := rfl

@[simp] private lemma upperUnip_10 (t : R) : upperUnip t 1 0 = 0 := rfl

@[simp] private lemma upperUnip_11 (t : R) : upperUnip t 1 1 = 1 := rfl

@[simp] private lemma sMat_00 : sMat R 0 0 = 0 := rfl

@[simp] private lemma sMat_01 : sMat R 0 1 = -1 := rfl

@[simp] private lemma sMat_10 : sMat R 1 0 = 1 := rfl

@[simp] private lemma sMat_11 : sMat R 1 1 = 0 := rfl

end entries

private lemma lowerUnip_neg_mul {R : Type*} [CommRing R] (t : R) :
    lowerUnip (-t) * lowerUnip t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_mul_apply]

private def sInvUnip {R : Type*} [CommRing R] (d : R) : SL(2, R) :=
  ⟨!![d, 1; -1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

@[simp] private lemma sInvUnip_00 {R : Type*} [CommRing R] (d : R) : sInvUnip d 0 0 = d := rfl

@[simp] private lemma sInvUnip_01 {R : Type*} [CommRing R] (d : R) : sInvUnip d 0 1 = 1 := rfl

@[simp] private lemma sInvUnip_10 {R : Type*} [CommRing R] (d : R) : sInvUnip d 1 0 = -1 := rfl

@[simp] private lemma sInvUnip_11 {R : Type*} [CommRing R] (d : R) : sInvUnip d 1 1 = 0 := rfl

private lemma sInvUnip_mul {R : Type*} [CommRing R] (d : R) :
    sInvUnip d * (sMat R * upperUnip d) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl_mul_apply]

private lemma gcd_val_dvd_of_mul {N : ℕ} [NeZero N] (δ y : ZMod N) :
    Nat.gcd y.val N ∣ Nat.gcd (δ * y).val N := by
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  rw [ZMod.val_mul, Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)]
  exact Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _

private lemma gcd_val_unit_mul {N : ℕ} [NeZero N] (δ : (ZMod N)ˣ) (y : ZMod N) :
    Nat.gcd ((δ : ZMod N) * y).val N = Nat.gcd y.val N := by
  refine Nat.dvd_antisymm ?_ (gcd_val_dvd_of_mul _ _)
  have := gcd_val_dvd_of_mul ((δ⁻¹ : (ZMod N)ˣ) : ZMod N) ((δ : ZMod N) * y)
  rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this

private lemma sum_cell {G ι : Type*} [Group G] [Fintype ι] (f : G → ℝ) (Bs T : Finset G)
    (r : ι → G) (hf : ∀ γ ∈ Bs, ∀ x, f (γ * x) = f x) (hmem : ∀ γ ∈ Bs, ∀ i, γ * r i ∈ T)
    (hinj : ∀ γ ∈ Bs, ∀ γ' ∈ Bs, ∀ i i', γ * r i = γ' * r i' → i = i')
    (hsurj : ∀ x ∈ T, ∃ γ ∈ Bs, ∃ i, γ * r i = x) :
    ∑ x ∈ T, f x = Bs.card * ∑ i, f (r i) := by
  have key : ∑ x ∈ T, f x = ∑ yi ∈ Bs ×ˢ (Finset.univ : Finset ι), f (yi.1 * r yi.2) := by
    symm
    refine Finset.sum_bij (fun yi _ => yi.1 * r yi.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨γ, i⟩ h
      exact hmem γ (Finset.mem_product.1 h).1 i
    · rintro ⟨γ, i⟩ h ⟨γ', i'⟩ h' e
      have hi := hinj γ (Finset.mem_product.1 h).1 γ' (Finset.mem_product.1 h').1 i i' e
      subst hi
      simp only at e
      rw [mul_right_cancel e]
    · intro x hx
      obtain ⟨γ, hγ, i, rfl⟩ := hsurj x hx
      exact ⟨(γ, i), Finset.mem_product.2 ⟨hγ, Finset.mem_univ _⟩, rfl⟩
  rw [key, Finset.sum_product, Finset.sum_congr rfl (fun γ hγ =>
    Finset.sum_congr rfl (fun i _ => hf γ hγ (r i))), Finset.sum_const, nsmul_eq_mul]

open Classical in
private lemma cardB_eq :
    (cardB S : ℝ) = ((Finset.univ.filter
      (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 0 = 0)).card : ℝ) := rfl

/-- The sum of a left-`B`-invariant function over `X_p(b)`, `1 ≤ b ≤ a`, is `|B|` times its sum over
the lower unipotents `[[1, 0], [p^b u, 1]]`, `u ∈ (ℤ/p^{a-b})ˣ`. -/
theorem sum_pCell_pos (f : SL(2, ZMod (S.p ^ S.a)) → ℝ)
    (hf : ∀ γ x : SL(2, ZMod (S.p ^ S.a)), γ 1 0 = 0 → f (γ * x) = f x) {b : ℕ} (hb1 : 1 ≤ b)
    (hba : b ≤ S.a) :
    ∑ x ∈ pCell S b, f x = cardB S * ∑ u : (ZMod (S.p ^ (S.a - b)))ˣ,
      f (lowerUnip ((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ) : ZMod (S.p ^ S.a))) := by
  rw [cardB_eq]
  have hab : S.p ^ b * S.p ^ (S.a - b) = S.p ^ S.a := by
    rw [← pow_add, Nat.add_sub_cancel' hba]
  have hpb : 0 < S.p ^ b := pow_pos S.hp.pos b
  have hlt : ∀ u : (ZMod (S.p ^ (S.a - b)))ˣ,
      S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val < S.p ^ S.a := fun u => by
    rw [← hab]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hpb
  refine sum_cell (ι := (ZMod (S.p ^ (S.a - b)))ˣ) f
    (Finset.univ.filter (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 0 = 0)) (pCell S b)
    (fun u => lowerUnip (((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ)) : ZMod (S.p ^ S.a)))
    (fun γ hγ x => hf γ x (Finset.mem_filter.1 hγ).2) ?_ ?_ ?_
  · intro γ hγ u
    have h10 := (Finset.mem_filter.1 hγ).2
    have hu := isUnit_11_of_10 γ h10
    simp only [pCell, Finset.mem_filter, Finset.mem_univ, true_and]
    have e : ∀ t : ZMod (S.p ^ S.a), (γ * lowerUnip t) 1 0 = γ 1 1 * t := fun t => by
      simp [sl_mul_apply, h10]
    rw [e, ← hu.unit_spec, gcd_val_unit_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt u), ← hab,
      Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (ZMod.val_coe_unit_coprime u), mul_one]
  · intro γ hγ γ' hγ' u u' e
    have h10 := (Finset.mem_filter.1 hγ).2
    have h10' := (Finset.mem_filter.1 hγ').2
    have e10 := congrArg (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 0) e
    have e11 := congrArg (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 1) e
    simp only [sl_mul_apply, h10, h10', lowerUnip_00, lowerUnip_01, lowerUnip_10, lowerUnip_11,
      zero_add, mul_one, mul_zero] at e10 e11
    rw [← e11] at e10
    have ht := (isUnit_11_of_10 γ h10).mul_left_cancel e10
    have hv := congrArg ZMod.val ht
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt u),
      Nat.mod_eq_of_lt (hlt u')] at hv
    exact Units.ext (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hpb hv))
  · intro x hx
    simp only [pCell, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hp10 : S.p ∣ (x 1 0).val :=
      (dvd_pow_self S.p (by omega : b ≠ 0)).trans (hx ▸ Nat.gcd_dvd_left _ _)
    have hnil : IsNilpotent (x 1 0) := by
      obtain ⟨k, hk⟩ := hp10
      refine ⟨S.a, ?_⟩
      rw [← ZMod.natCast_zmod_val (x 1 0), hk, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have hu : IsUnit (x 1 1) := by
      have h1 := sl_det x
      have h2 : x 0 0 * x 1 1 = 1 + x 0 1 * x 1 0 := by linear_combination h1
      have h3 : IsUnit (x 0 0 * x 1 1) := by
        rw [h2]; exact ((Commute.all _ _).isNilpotent_mul_left hnil).isUnit_one_add
      exact isUnit_of_mul_isUnit_right h3
    set t : ZMod (S.p ^ S.a) := ((hu.unit⁻¹ : (ZMod (S.p ^ S.a))ˣ) : ZMod _) * x 1 0 with ht
    have hgt : Nat.gcd t.val (S.p ^ S.a) = S.p ^ b := by rw [ht, gcd_val_unit_mul, hx]
    obtain ⟨w, hw⟩ : S.p ^ b ∣ t.val := hgt ▸ Nat.gcd_dvd_left _ _
    have hwlt : w < S.p ^ (S.a - b) := by
      have := ZMod.val_lt t
      rw [hw, ← hab] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have hwc : Nat.Coprime w (S.p ^ (S.a - b)) := by
      have := hgt
      rw [hw, ← hab, Nat.gcd_mul_left] at this
      exact Nat.eq_of_mul_eq_mul_left hpb (this.trans (mul_one _).symm)
    let u := ZMod.unitOfCoprime w hwc
    have huv : (u : ZMod (S.p ^ (S.a - b))).val = w := by
      simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt hwlt]
    have htu : ((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ) : ZMod (S.p ^ S.a)) = t := by
      rw [huv, ← hw, ZMod.natCast_zmod_val]
    refine ⟨x * lowerUnip (-t), ?_, u, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [sl_mul_apply]
      simp only [lowerUnip_00, lowerUnip_10]
      linear_combination (-(x 1 0)) * hu.mul_val_inv
    · rw [htu, mul_assoc, lowerUnip_neg_mul, mul_one]

/-- The sum of a left-`B`-invariant function over `X_p(0)` is `|B|` times its sum over the
`[[0, -1], [1, 0]] · [[1, d], [0, 1]]`, `d ∈ ℤ/p^a`. -/
theorem sum_pCell_zero (f : SL(2, ZMod (S.p ^ S.a)) → ℝ)
    (hf : ∀ γ x : SL(2, ZMod (S.p ^ S.a)), γ 1 0 = 0 → f (γ * x) = f x) :
    ∑ x ∈ pCell S 0, f x = cardB S * ∑ d : ZMod (S.p ^ S.a), f (sMat _ * upperUnip d) := by
  rw [cardB_eq]
  refine sum_cell f _ _ (fun d : ZMod (S.p ^ S.a) => sMat _ * upperUnip d)
    (fun γ hγ x => hf γ x (Finset.mem_filter.1 hγ).2) ?_ ?_ ?_
  · intro γ hγ d
    have h10 := (Finset.mem_filter.1 hγ).2
    have hu := isUnit_11_of_10 γ h10
    simp only [pCell, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero]
    have e : (γ * (sMat (ZMod (S.p ^ S.a)) * upperUnip d) : SL(2, ZMod (S.p ^ S.a))) 1 0 =
        γ 1 1 := by
      simp [sl_mul_apply, h10]
    rw [e, ← hu.unit_spec]
    exact ZMod.val_coe_unit_coprime _
  · intro γ hγ γ' hγ' d d' e
    have h10 := (Finset.mem_filter.1 hγ).2
    have h10' := (Finset.mem_filter.1 hγ').2
    have e10 := congrArg (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 0) e
    have e11 := congrArg (fun x : SL(2, ZMod (S.p ^ S.a)) => x 1 1) e
    simp only [Fin.isValue, sl_mul_apply, h10, h10', sMat_00, sMat_01, sMat_10, sMat_11,
        upperUnip_00, upperUnip_01, upperUnip_10, upperUnip_11, mul_one, one_mul, mul_zero,
        zero_mul, add_zero, zero_add, mul_neg, neg_zero] at e10 e11
    rw [← e10] at e11
    exact (isUnit_11_of_10 γ h10).mul_left_cancel e11
  · intro x hx
    simp only [pCell, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero] at hx
    have hu : IsUnit (x 1 0) := by
      rw [← ZMod.natCast_zmod_val (x 1 0)]
      exact (ZMod.isUnit_iff_coprime _ _).2 hx
    refine ⟨x * sInvUnip (((hu.unit⁻¹ : (ZMod (S.p ^ S.a))ˣ) : ZMod _) * x 1 1), ?_,
      ((hu.unit⁻¹ : (ZMod (S.p ^ S.a))ˣ) : ZMod _) * x 1 1, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [sl_mul_apply]
      simp only [sInvUnip_10, sInvUnip_00]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
      ring
    · rw [mul_assoc, sInvUnip_mul, mul_one]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
