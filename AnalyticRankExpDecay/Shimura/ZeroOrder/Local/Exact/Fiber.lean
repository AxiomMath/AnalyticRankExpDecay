module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Slash

import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Sum
import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.AL
import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Slash
import AnalyticRankExpDecay.Twists.AtkinLi.Core

/-!
# The `p`- and `M`-coordinates of `SL₂(ℤ/q)`, for `q = p M`, `p ∤ M`

Every `x ∈ SL₂(ℤ/q)` has a `p`-part `χ x ∈ SL₂(ℤ/p)` and an `M`-part `ψ x ∈ SL₂(ℤ/M)` (`pPart`,
`mPart`). For `Y ∈ SL₂(ℤ/M)` let `ι Y ∈ SL₂(ℤ)` be a lift of `Y` with `ι Y ≡ 1 (mod p)` (`iota`).
The coefficient `A(x, n)` depends only on `ψ x` and the `p`-type of `x`:

* if `χ(x)₁₀ = 0` then `A(x, n) = slashCoeff g (ι (ψ x)) n` (`slashCoeffMod_eq_of_pPart`);
* if `χ(x)₁₀ ≠ 0` then `‖A(x, n)‖ = κ ‖slashCoeff g (ι (conjD p (ψ x))) (p n)‖`
  (`norm_slashCoeffMod_of_pPart_ne`, by Atkin–Lehner);
* `a(p) slashCoeff g (ι Y) m = [p ∣ m] slashCoeff g (ι (conjD p Y)) (p m)` (`up_iota`, by `U_p`).

With `S(c', n) = ∑_{Y : gcd(Y₁₀, M) = c'} ‖slashCoeff g (ι Y) n‖²` (`sumS`), fibering over the
`M`-part gives `∑_{gcd(x₁₀, q) = p c'} ‖A(x, n)‖² = N₁ S(c', n)` and
`∑_{gcd(x₁₀, q) = c'} ‖A(x, n)‖² = N₀ κ² S(c', p n)`, while
`S(c', p^{e+1} n') = |a(p)|^{2e} S(c', p n')`
and `S(c', n') = 0` for `p ∤ n'`.

## Main results

* `sum_slashCoeffMod_one`, `exists_sum_slashCoeffMod_zero`: the two fibered sums.
* `sumS_pow`, `sumS_eq_zero`: the dependence of `S(c', n)` on `v_p(n)`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm TauCeti.ExactDivisor

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact

open Hecke

variable {g : HolomorphicNewform} {p M : ℕ} [NeZero M]

/-- Reduction `SL₂(ℤ) → SL₂(ℤ/N)`. -/
def redN (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

theorem redN_apply (N : ℕ) (σ : SL(2, ℤ)) (i j : Fin 2) :
    (redN N σ) i j = ((σ i j : ℤ) : ZMod N) := rfl

/-- The `M`-part `SL₂(ℤ/q) → SL₂(ℤ/M)`. -/
def mPart (hqM : g.q = p * M) : SL(2, ZMod g.q) →* SL(2, ZMod M) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (⟨p, by rw [hqM, mul_comm]⟩ : M ∣ g.q) (ZMod M))

/-- The `p`-part `SL₂(ℤ/q) → SL₂(ℤ/p)`. -/
def pPart (hqM : g.q = p * M) : SL(2, ZMod g.q) →* SL(2, ZMod p) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (⟨M, hqM⟩ : p ∣ g.q) (ZMod p))

omit [NeZero M] in
theorem mPart_reductionHom (hqM : g.q = p * M) (σ : SL(2, ℤ)) : mPart hqM (reductionHom g σ) = redN
    M σ := by
  ext i j
  simp [mPart, reductionHom, redN]

omit [NeZero M] in
theorem pPart_reductionHom (hqM : g.q = p * M) (σ : SL(2, ℤ)) : pPart hqM (reductionHom g σ) = redN
    p σ := by
  ext i j
  simp [pPart, reductionHom, redN]

omit [NeZero M] in
theorem cast_lift_M (hqM : g.q = p * M) (x : SL(2, ZMod g.q)) (i j : Fin 2) :
    (((lift g x) i j : ℤ) : ZMod M) = mPart hqM x i j := by
  rw [← redN_apply, ← mPart_reductionHom hqM, reductionHom_lift]

omit [NeZero M] in
theorem cast_lift_p (hqM : g.q = p * M) (x : SL(2, ZMod g.q)) (i j : Fin 2) :
    (((lift g x) i j : ℤ) : ZMod p) = pPart hqM x i j := by
  rw [← redN_apply, ← pPart_reductionHom hqM, reductionHom_lift]

omit [NeZero M] in
theorem coprime_of_prime (hp : p.Prime) (hpM : ¬ p ∣ M) : Nat.Coprime p M :=
  (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM

/-- A lift `SL₂(ℤ/M) → SL₂(ℤ)` that is `≡ 1 (mod p)`. -/
def iota (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) : SL(2, ℤ) :=
  (Hecke.exists_lift_one_mod_coprime (coprime_of_prime hp hpM).symm Y).choose

theorem redN_iota (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) :
    redN M (iota hp hpM Y) = Y :=
  (Hecke.exists_lift_one_mod_coprime (coprime_of_prime hp hpM).symm Y).choose_spec.1

theorem redN_iota_p (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) :
    redN p (iota hp hpM Y) = 1 :=
  (Hecke.exists_lift_one_mod_coprime (coprime_of_prime hp hpM).symm Y).choose_spec.2

theorem cast_iota_M (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) (i j : Fin 2) :
    (((iota hp hpM Y) i j : ℤ) : ZMod M) = Y i j := by
  rw [← redN_apply, redN_iota]

theorem dvd_iota_sub_one (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) (i j : Fin 2) :
    (p : ℤ) ∣ (iota hp hpM Y) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun z : SL(2, ZMod p) => z i j) (redN_iota_p hp hpM Y)
  simp only [redN_apply, Matrix.SpecialLinearGroup.coe_one] at h
  push_cast
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

theorem dvd_iota_one_zero (hp : p.Prime) (hpM : ¬ p ∣ M) (Y : SL(2, ZMod M)) :
    (p : ℤ) ∣ (iota hp hpM Y) 1 0 := by
  simpa using dvd_iota_sub_one hp hpM Y 1 0

/-- `p` as a unit modulo `M`. -/
def primeUnit (hp : p.Prime) (hpM : ¬ p ∣ M) : (ZMod M)ˣ :=
  ZMod.unitOfCoprime p (coprime_of_prime hp hpM)

omit [NeZero M] in
theorem coe_primeUnit (hp : p.Prime) (hpM : ¬ p ∣ M) : ((primeUnit hp hpM : (ZMod M)ˣ) : ZMod M) =
    p :=
  ZMod.coe_unitOfCoprime _ _

variable (hp : p.Prime) (hqM : g.q = p * M) (hpM : ¬ p ∣ M)

include hp hqM hpM

/-- At a cusp with `p ∣ c`. -/
theorem slashCoeffMod_eq_of_pPart (x : SL(2, ZMod g.q)) (hx : pPart hqM x 1 0 = 0) (n : ℕ) :
    slashCoeffMod g x n = slashCoeff g (iota hp hpM (mPart hqM x)) n := by
  unfold slashCoeffMod
  rw [slashCoeff_eq_of_mod hqM (coprime_of_prime hp hpM) ?_ (dvd_iota_one_zero hp hpM _) ?_]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_lift_p hqM, hx]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [cast_lift_M hqM, cast_lift_M hqM, cast_iota_M, cast_iota_M]
    ring

/-- At a cusp with `p ∤ c` (Atkin–Lehner). -/
theorem norm_slashCoeffMod_of_pPart_ne {W : Matrix (Fin 2) (Fin 2) ℤ}
    (hW : IsAtkinLehnerMatrix g.q p W)
    {C : ℂ} (hC : ⇑g.f ∣[(g.k : ℤ)] atkinLehnerGL hp.pos hW = C • ⇑g.f) (hC0 : C ≠ 0)
    (x : SL(2, ZMod g.q)) (hx : pPart hqM x 1 0 ≠ 0) (n : ℕ) :
    ‖slashCoeffMod g x n‖ = ‖C‖ / ‖(p : ℂ) ^ ((g.k : ℤ) - 1)‖ *
      ‖slashCoeff g (iota hp hpM (conjD (primeUnit hp hpM) (mPart hqM x))) (p * n)‖ := by
  have hσ : ¬ (p : ℤ) ∣ (lift g x) 1 0 := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_lift_p hqM]
  obtain ⟨ρ, hρp, hρM, hnorm⟩ := al_slashCoeff hp hqM hpM hW hC hC0 (lift g x) hσ
  unfold slashCoeffMod
  rw [hnorm n, slashCoeff_eq_of_mod hqM (coprime_of_prime hp hpM) hρp (dvd_iota_one_zero hp hpM _)]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hρM
  push_cast at h ⊢
  rw [cast_lift_M hqM, cast_lift_M hqM] at h
  rw [cast_iota_M, cast_iota_M]
  simp only [conjD_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, coe_primeUnit]
  linear_combination h

/-- `U_p` at the lifts `ι Y`. -/
theorem up_iota (Y : SL(2, ZMod M)) (m : ℕ) :
    aCoef g p * slashCoeff g (iota hp hpM Y) m =
      if p ∣ m then slashCoeff g (iota hp hpM (conjD (primeUnit hp hpM) Y)) (p * m) else 0 := by
  obtain ⟨γ, hγ10, hγ11, hγ⟩ := up_slashCoeff hp hqM hpM (iota hp hpM Y) (dvd_iota_sub_one hp hpM Y)
  rw [hγ m]
  have hγp : (p : ℤ) ∣ γ 1 0 := ⟨_, hγ10⟩
  rw [slashCoeff_eq_of_mod hqM (coprime_of_prime hp hpM) hγp (dvd_iota_one_zero hp hpM _)]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hγ10, hγ11]
  push_cast
  rw [cast_iota_M, cast_iota_M, cast_iota_M, cast_iota_M]
  simp only [conjD_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, coe_primeUnit]
  ring

theorem slashCoeff_iota_eq_zero (Y : SL(2, ZMod M)) {m : ℕ} (hm : ¬ p ∣ m) :
    slashCoeff g (iota hp hpM Y) m = 0 :=
  slashCoeff_eq_zero_of_not_dvd hp hqM (dvd_iota_one_zero hp hpM Y) hm

omit [NeZero M] in
/-- `gcd(x₁₀, q)` splits into its `p`- and `M`-parts. -/
theorem gcd_val_split (x : SL(2, ZMod g.q)) :
    Nat.gcd (x 1 0).val g.q =
      (if pPart hqM x 1 0 = 0 then p else 1) * Nat.gcd (mPart hqM x 1 0).val M := by
  set v := (x 1 0).val
  have hchi : pPart hqM x 1 0 = (v : ZMod p) := by
    change (ZMod.castHom (⟨M, hqM⟩ : p ∣ g.q) (ZMod p)) (x 1 0) = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hpsi : (mPart hqM x 1 0).val = v % M := by
    change ((ZMod.castHom (⟨p, by rw [hqM, mul_comm]⟩ : M ∣ g.q) (ZMod M)) (x 1 0)).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hsplit : Nat.gcd v g.q = Nat.gcd v p * Nat.gcd v M := by
    rw [hqM]; exact Nat.Coprime.gcd_mul v (coprime_of_prime hp hpM)
  rw [hsplit, hpsi, hchi, ← Nat.gcd_rec M v, Nat.gcd_comm M v]
  congr 1
  by_cases h : p ∣ v
  · rw [ite_eq_left ((ZMod.natCast_eq_zero_iff v p).mpr h), Nat.gcd_eq_right h]
  · rw [ite_eq_right (fun h' => h ((ZMod.natCast_eq_zero_iff v p).mp h'))]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)

omit [NeZero M] hp hqM in
theorem not_dvd_of_dvd_M {c : ℕ} (hc : c ∣ M) : ¬ p ∣ c := fun h => hpM (h.trans hc)

omit [NeZero M] in
/-- `gcd(x₁₀, q) = p^b c'` in coordinates. -/
theorem gcd_val_eq_iff (x : SL(2, ZMod g.q)) {b c' : ℕ} (hb : b ≤ 1) (hc' : c' ∣ M) :
    Nat.gcd (x 1 0).val g.q = p ^ b * c' ↔
      (pPart hqM x 1 0 = 0 ↔ b = 1) ∧ Nat.gcd (mPart hqM x 1 0).val M = c' := by
  rw [gcd_val_split hp hqM hpM]
  have hpc' := not_dvd_of_dvd_M hpM hc'
  have hpd := not_dvd_of_dvd_M hpM (Nat.gcd_dvd_right (mPart hqM x 1 0).val M)
  have hp0 : 0 < p := hp.pos
  interval_cases b
  · by_cases h : pPart hqM x 1 0 = 0
    · rw [ite_eq_left h, pow_zero, one_mul]
      constructor
      · intro h'; exact absurd ⟨_, h'.symm⟩ hpc'
      · rintro ⟨h1, _⟩; exact absurd (h1.mp h) zero_ne_one
    · rw [ite_eq_right h, pow_zero, one_mul, one_mul]
      constructor
      · intro h'; exact ⟨iff_of_false h zero_ne_one, h'⟩
      · rintro ⟨_, h2⟩; exact h2
  · by_cases h : pPart hqM x 1 0 = 0
    · rw [ite_eq_left h, pow_one]
      constructor
      · intro h'; exact ⟨iff_of_true h rfl, Nat.eq_of_mul_eq_mul_left hp0 h'⟩
      · rintro ⟨_, h2⟩; rw [h2]
    · rw [ite_eq_right h, pow_one, one_mul]
      constructor
      · intro h'; exact absurd ⟨_, h'⟩ hpd
      · rintro ⟨h1, _⟩; exact absurd (h1.mpr rfl) h

omit hp hqM hpM in
theorem sum_conjD (u : (ZMod M)ˣ) (c' : ℕ) (f : SL(2, ZMod M) → ℝ) :
    ∑ Y ∈ Finset.univ.filter (fun Y : SL(2, ZMod M) => Nat.gcd (Y 1 0).val M = c'),
        f (conjD u Y) =
      ∑ Y ∈ Finset.univ.filter (fun Y : SL(2, ZMod M) => Nat.gcd (Y 1 0).val M = c'), f Y := by
  refine Finset.sum_nbij' (conjD u) (conjD u⁻¹) (fun Y hY => ?_) (fun Y hY => ?_)
    (fun Y _ => ?_) (fun Y _ => ?_) (fun Y _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    simp only [conjD_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [gcd_val_mul_unit, hY]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    simp only [conjD_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [gcd_val_mul_unit, hY]
  · rw [conjD_conjD, inv_mul_cancel, conjD_one]
  · rw [conjD_conjD, mul_inv_cancel, conjD_one]

/-- `N_b`: the number of `x` with `ψ x = 1` and `p`-type `b`. -/
def cardN (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : SL(2, ZMod g.q) => (pPart hqM x 1 0 = 0 ↔ b = 1) ∧
    mPart hqM x = 1)).card

omit [NeZero M] hp hpM in
theorem cardN_def (b : ℕ) : cardN hqM b = (Finset.univ.filter (fun x : SL(2, ZMod g.q) =>
    (pPart hqM x 1 0 = 0 ↔ b = 1) ∧ mPart hqM x = 1)).card := rfl

theorem card_fiber_mPart (b : ℕ) (Y : SL(2, ZMod M)) :
    (Finset.univ.filter (fun x : SL(2, ZMod g.q) => (pPart hqM x 1 0 = 0 ↔ b = 1) ∧
      mPart hqM x = Y)).card = cardN hqM b := by
  set w := reductionHom g (iota hp hpM Y)
  have hψ : mPart hqM w = Y := by rw [mPart_reductionHom, redN_iota]
  have hχ : pPart hqM w = 1 := by rw [pPart_reductionHom, redN_iota_p]
  rw [cardN_def]
  refine Finset.card_nbij' (fun x => w⁻¹ * x) (fun x => w * x) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => by simp) (fun x _ => by simp)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [map_mul, map_mul, map_inv, map_inv, hχ, hψ, hx.2, inv_one, one_mul, inv_mul_cancel]
    exact ⟨hx.1, rfl⟩
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [map_mul, map_mul, hχ, hψ, hx.2, one_mul, mul_one]
    exact ⟨hx.1, rfl⟩

/-- The fibration over the `M`-part. -/
theorem sum_slashCoeffMod_fiber (b c' n : ℕ) (hb : b ≤ 1) (hc' : c' ∣ M) (Φ : SL(2, ZMod M) → ℝ)
    (hΦ : ∀ x, (pPart hqM x 1 0 = 0 ↔ b = 1) → ‖slashCoeffMod g x n‖ ^ 2 = Φ (mPart hqM x)) :
    ∑ x ∈ Finset.univ.filter
        (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = p ^ b * c'), ‖slashCoeffMod g x n‖ ^
            2 =
      cardN hqM b *
        ∑ Y ∈ Finset.univ.filter (fun Y : SL(2, ZMod M) => Nat.gcd (Y 1 0).val M = c'), Φ Y := by
  classical
  rw [Finset.filter_congr (fun x _ => gcd_val_eq_iff hp hqM hpM x hb hc')]
  rw [Finset.sum_congr rfl (fun x hx => hΦ x (Finset.mem_filter.mp hx).2.1)]
  rw [← Finset.sum_fiberwise _ (mPart hqM)]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul]
  by_cases hY : Nat.gcd (Y 1 0).val M = c'
  · rw [ite_eq_left hY, ← card_fiber_mPart hp hqM hpM b Y]
    congr 3
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2, hY]⟩, h2⟩
  · rw [ite_eq_right hY]
    convert zero_mul (Φ Y)
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, h1⟩, h2⟩
    exact hY (by rw [← h2, h1])

/-- `S(c', n) = ∑_{Y : gcd(Y₁₀, M) = c'} ‖slashCoeff g (ι Y) n‖²`. -/
def sumS (c' n : ℕ) : ℝ :=
  ∑ Y ∈ Finset.univ.filter (fun Y : SL(2, ZMod M) => Nat.gcd (Y 1 0).val M = c'),
    ‖slashCoeff g (iota hp hpM Y) n‖ ^ 2

omit hqM in
theorem sumS_def (c' n : ℕ) : sumS (g := g) hp hpM c' n =
    ∑ Y ∈ Finset.univ.filter (fun Y : SL(2, ZMod M) => Nat.gcd (Y 1 0).val M = c'),
      ‖slashCoeff g (iota hp hpM Y) n‖ ^ 2 := rfl

theorem sumS_up (c' m : ℕ) (hm : p ∣ m) :
    sumS (g := g) hp hpM c' (p * m) = ‖aCoef g p‖ ^ 2 * sumS (g := g) hp hpM c' m := by
  rw [sumS_def, sumS_def, ← sum_conjD (primeUnit hp hpM) c', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  have h := up_iota hp hqM hpM Y m
  rw [ite_eq_left hm] at h
  rw [← h, norm_mul, mul_pow]

/-- `S(c', m) = 0` for `p ∤ m`. -/
theorem sumS_eq_zero (c' m : ℕ) (hm : ¬ p ∣ m) : sumS (g := g) hp hpM c' m = 0 := by
  rw [sumS_def]
  refine Finset.sum_eq_zero (fun Y _ => ?_)
  rw [slashCoeff_iota_eq_zero hp hqM hpM Y hm]
  simp

/-- `S(c', p^{e+1} n') = |a(p)|^{2e} S(c', p n')`. -/
theorem sumS_pow (c' n' : ℕ) (e : ℕ) :
    sumS (g := g) hp hpM c' (p ^ (e + 1) * n') =
      (‖aCoef g p‖ ^ 2) ^ e * sumS (g := g) hp hpM c' (p * n') := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show p ^ (e + 1 + 1) * n' = p * (p ^ (e + 1) * n') by ring,
      sumS_up hp hqM hpM c' _ (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero e)) _), ih]
    ring

/-- The classes with `p ∣ c`. -/
theorem sum_slashCoeffMod_one (c' n : ℕ) (hc' : c' ∣ M) :
    ∑ x ∈ Finset.univ.filter
        (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = p ^ 1 * c'), ‖slashCoeffMod g x n‖ ^
            2 =
      cardN hqM 1 * sumS (g := g) hp hpM c' n := by
  rw [sum_slashCoeffMod_fiber hp hqM hpM 1 c' n le_rfl hc'
      (fun Y => ‖slashCoeff g (iota hp hpM Y) n‖ ^ 2), sumS_def]
  intro x hx
  rw [slashCoeffMod_eq_of_pPart hp hqM hpM x (hx.mpr rfl)]

/-- The classes with `p ∤ c` (Atkin–Lehner). -/
theorem exists_sum_slashCoeffMod_zero : ∃ κ : ℝ, ∀ c' n : ℕ, c' ∣ M →
    ∑ x ∈ Finset.univ.filter
        (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = p ^ 0 * c'), ‖slashCoeffMod g x n‖ ^
            2 =
      cardN hqM 0 * (κ * sumS (g := g) hp hpM c' (p * n)) := by
  have hpq : p ∣ g.q := ⟨M, hqM⟩
  have hex : p ∥ g.q := TauCeti.Nat.isExactDivisor_iff.mpr ⟨hpq, by
    rw [hqM, Nat.mul_div_cancel_left _ hp.pos]; exact coprime_of_prime hp hpM⟩
  have hW := isAtkinLehnerMatrix_atkinLehnerMatrix hex
  have hslash := slash_atkinLehnerGL_newform (toNewform g) (toNewform_χ g) hex hp.pos hW
  rw [coe_toNewform] at hslash
  set C : ℂ := (atkinLehnerNormalizer p (g.k : ℤ))⁻¹ *
    (toNewform g).atkinLehnerSign (toNewform_χ g) hex
  have hC0 : C ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (atkinLehnerNormalizer_ne_zero hex.ne_zero _)) ?_
    rcases (toNewform g).atkinLehnerSign_eq_one_or_neg_one (toNewform_χ g) hex with h | h <;>
      rw [h] <;> norm_num
  refine ⟨(‖C‖ / ‖(p : ℂ) ^ ((g.k : ℤ) - 1)‖) ^ 2, fun c' n hc' => ?_⟩
  rw [sum_slashCoeffMod_fiber hp hqM hpM 0 c' n zero_le_one hc'
    (fun Y => (‖C‖ / ‖(p : ℂ) ^ ((g.k : ℤ) - 1)‖) ^ 2 *
      ‖slashCoeff g (iota hp hpM (conjD (primeUnit hp hpM) Y)) (p * n)‖ ^ 2)]
  · rw [← Finset.mul_sum, sum_conjD (primeUnit hp hpM) c'
      (fun Y => ‖slashCoeff g (iota hp hpM Y) (p * n)‖ ^ 2), sumS_def]
  · intro x hx
    have hx' : pPart hqM x 1 0 ≠ 0 := fun h => zero_ne_one (hx.mp h)
    rw [norm_slashCoeffMod_of_pPart_ne hp hqM hpM hW hslash hC0 x hx' n, mul_pow]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact
