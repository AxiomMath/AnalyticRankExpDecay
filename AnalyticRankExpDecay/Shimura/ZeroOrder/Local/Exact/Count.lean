module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Beta

/-!
# Cusp sums as sums over `SL₂(ℤ/q)`

The cusp classes of `Γ(q)` are the cosets `x H` of `H = ±⟨T⟩` in `SL₂(ℤ/q)` (`clsX`), and every
class has the same number `K = |H|` of elements (`cardH`). The coefficients `‖A(x, n)‖² =
‖slashCoeff g (lift x) n‖²` are class functions, so

`∑_{x ∈ SL₂(ℤ/q), gcd(x₁₀, q) = c} ‖A(x, n)‖² = K · β(c, n)`   (`sum_slashCoeffMod_eq`).

## Main definitions

* `clsX x`: the cusp class of `x ∈ SL₂(ℤ/q)`.
* `cardH`: the common size `K` of the cusp classes.

## Main results

* `card_fiber_clsX`: every cusp class has `K` elements.
* `sum_slashCoeffMod_eq`: the sum over `SL₂(ℤ/q)` is `K` times `β(c, n)`.
-/

@[expose] public noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.RankinSelberg
open scoped MatrixGroups

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact

open Hecke

variable (g : HolomorphicNewform)

/-- The cusp class of `x ∈ SL₂(ℤ/q)`. -/
def clsX (x : SL(2, ZMod g.q)) : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q :=
  cuspClass g (lift g x)

theorem clsX_reductionHom (σ : SL(2, ℤ)) : clsX g (reductionHom g σ) = cuspClass g σ :=
  cuspClass_eq_of_reductionHom_eq g (reductionHom_lift g _)

theorem clsX_mul_left {x x' : SL(2, ZMod g.q)} (h : clsX g x = clsX g x')
    (z : SL(2, ZMod g.q)) : clsX g (z * x) = clsX g (z * x') := by
  obtain ⟨γ, hγ, j, hσ | hσ⟩ := exists_of_cuspClass_eq g h
  · have hx' : x' = x * reductionHom g (ModularGroup.T ^ j) := by
      have := congrArg (reductionHom g) hσ
      rwa [reductionHom_lift, mul_assoc, reductionHom_Gamma_mul g hγ, map_mul, reductionHom_lift]
          at this
    unfold clsX
    symm
    apply cuspClass_eq_of_reductionHom_eq_mul g (j := j)
    left
    rw [reductionHom_lift, reductionHom_lift, hx', mul_assoc]
  · have hx' : x' = -(x * reductionHom g (ModularGroup.T ^ j)) := by
      have := congrArg (reductionHom g) hσ
      rwa [reductionHom_lift, reductionHom_neg, mul_assoc, reductionHom_Gamma_mul g hγ, map_mul,
          reductionHom_lift] at this
    unfold clsX
    symm
    apply cuspClass_eq_of_reductionHom_eq_mul g (j := j)
    right
    rw [reductionHom_lift, reductionHom_lift, hx', mul_neg, mul_assoc]

open Classical in
/-- `K`: the number of elements of a cusp class. -/
def cardH : ℕ := (Finset.univ.filter (fun x : SL(2, ZMod g.q) => clsX g x = clsX g 1)).card

open Classical in
/-- Every cusp class has `K = cardH g` elements. -/
theorem card_fiber_clsX (r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :
    (Finset.univ.filter (fun x : SL(2, ZMod g.q) => clsX g x = r)).card =
      cardH g := by
  set z := reductionHom g (cuspRepSL2 r)
  have hz : clsX g z = r := by rw [clsX_reductionHom, cuspClass_cuspRepSL2]
  unfold cardH
  symm
  refine Finset.card_nbij' (fun y => z * y) (fun y => z⁻¹ * y) (fun y hy => ?_) (fun y hy => ?_)
    (fun y _ => by simp) (fun y _ => by simp)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [clsX_mul_left g hy z, mul_one, hz]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    have := clsX_mul_left g (hy.trans hz.symm) z⁻¹
    rwa [inv_mul_cancel] at this

open Classical in
theorem cardH_pos : 0 < cardH g :=
  Finset.card_pos.mpr ⟨1, by simp⟩

theorem cuspDen_lift (x : SL(2, ZMod g.q)) :
    cuspDen g (lift g x) = Nat.gcd (x 1 0).val g.q := by
  rw [cuspDen_eq_gcd_val, reductionHom_lift]

open Classical in
/-- The sum over `SL₂(ℤ/q)` is `K` times the sum over the cusp classes. -/
theorem sum_slashCoeffMod_eq (c n : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = c),
        ‖slashCoeffMod g x n‖ ^ 2 = (cardH g : ℝ) * ∑ r ∈ cuspSet g c, ‖slashCoeff g (cuspRepSL2 r)
            n‖ ^ 2 := by
  classical
  have := cuspFintype g
  rw [← Finset.sum_fiberwise _ (clsX g)]
  have hr : ∀ r, ∑ x ∈ (Finset.univ.filter
      (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = c)).filter (fun x => clsX g x = r),
        ‖slashCoeffMod g x n‖ ^ 2 =
      if r ∈ cuspSet g c then (cardH g : ℝ) * ‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 else 0 := by
    intro r
    have hden : ∀ x : SL(2, ZMod g.q), clsX g x = r →
        Nat.gcd (x 1 0).val g.q = cuspDen g (cuspRepSL2 r) := by
      intro x hx
      rw [← cuspDen_lift]
      exact cuspDen_eq_of_cuspClass_eq g ((cuspClass_cuspRepSL2 g r).trans hx.symm)
    have hval : ∀ x : SL(2, ZMod g.q), clsX g x = r →
        ‖slashCoeffMod g x n‖ = ‖slashCoeff g (cuspRepSL2 r) n‖ := by
      intro x hx
      exact norm_slashCoeff_eq_of_cuspClass_eq g ((cuspClass_cuspRepSL2 g r).trans hx.symm) n
    by_cases hrc : r ∈ cuspSet g c
    · rw [ite_eq_left hrc]
      rw [mem_cuspSet] at hrc
      have hset : (Finset.univ.filter
          (fun x : SL(2, ZMod g.q) => Nat.gcd (x 1 0).val g.q = c)).filter
            (fun x => clsX g x = r) = Finset.univ.filter (fun x => clsX g x = r) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hx
        rw [hden x hx, hrc]
      rw [hset, Finset.sum_congr rfl (fun x hx => by
        rw [hval x (Finset.mem_filter.mp hx).2]), Finset.sum_const, card_fiber_clsX,
        nsmul_eq_mul]
    · rw [ite_eq_right hrc]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact absurd (by rw [mem_cuspSet, ← hden x hx.2, hx.1]) hrc
  rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.mul_sum]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact
