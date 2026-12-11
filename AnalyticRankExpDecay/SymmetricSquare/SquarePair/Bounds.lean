module

public import AnalyticRankExpDecay.SymmetricSquare.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Field

import PrimeNumberTheoremAnd.ZetaBounds

import AnalyticRankExpDecay.Analysis.Complex.InfiniteProduct
import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NumberTheory.Zeta.RightOfOne
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.SymmetricSquare.EulerProduct
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.EulerProduct
import Mathlib.Tactic.Lemma

/-!
# Uniform bounds for the square-pair residual and the symmetric-square `L`-function

At a prime `p ∉ S_g` with `p ∤ q_h`, the local factor `𝒥_{h,p}(u, v)` of the square-pair residual
is a rational function of `x = p^{-1/2-u}`, `y = p^{-1/2-v}` and `λ = λ_h(p)`; an explicit
algebraic identity (`recip_local_identity`) writes it as `1 + O(p^{-1-4ε})` on
`Re u, Re v > -1/4 + ε`, uniformly in the imaginary parts. Multiplying over the primes gives the
uniform bound for `𝒥_h`. The second part bounds the square-pair majorant and the
symmetric-square `L`-function: its local polynomials have degree at most four, constant term one
and no zero in the open unit disc (from `RamanujanPetersson`), so each local factor is at most
`(1 - p^{-σ})^{-4}` and `L(·, sym² h)` is bounded by `ζ(σ)⁴` for `σ > 1`.

## Main results

* `SquarePair.squarePairResidual_norm_le`: if every prime of `q_h` lies in `S_g`, then
  `𝒥_h(u, v)` is bounded on `Re u, Re v ≥ -1/8`;
* `SquarePair.squarePair_majorant_summable`: the majorant
  `∑_{n₁ n₂ = □} d(n₁) d(n₂) (n₁ n₂)^{-1/2-δ}` converges for `δ > 0`;
* `SquarePair.symmetricSquareL_norm_le_zeta`: `‖L(z, sym² h)‖ ≤ ζ(Re z)⁴` for `Re z > 1`;
* `SquarePair.symmetricSquareL_strip_growth`: `L(σ + it, sym² h) ≪ (1 + |t|)^{6r+ε}` on
  `1 - 4r ≤ σ ≤ 1 + r` (convexity to the left of `1`, the bound to the right of `1` from
  `NumberTheory/Zeta/RightOfOne`);
* `SquarePair.prod_symmetricSquareLocalFactor_inv_norm_le`,
  `SquarePair.deletedSymmetricSquareL_differentiable`: finite products of reciprocal local factors
  are bounded on `Re z ≥ 0`, and the deleted symmetric-square `L`-function is entire.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace SquarePair

open Filter Topology Complex

/-- `P(t) = (1 - t)(1 - (λ² - 2) t + t²)`,
    the reciprocal symmetric-square factor at a good prime. -/
private noncomputable def recipP (lam t : ℂ) : ℂ := (1 - t) * (1 - (lam ^ 2 - 2) * t + t ^ 2)

/-- `T = (1 - xy) P(x²) P(xy) P(y²)`. -/
private noncomputable def recipT (lam x y : ℂ) : ℂ :=
  (1 - x * y) * recipP lam (x ^ 2) * recipP lam (x * y) * recipP lam (y ^ 2)

/-- `W = E · T`, a polynomial. -/
private noncomputable def recipW (lam x y : ℂ) : ℂ :=
  ((1 + x ^ 2) * (1 + y ^ 2) + lam ^ 2 * (x * y)) * (1 - x * y) * (1 - x ^ 2) * (1 - y ^ 2) *
    recipP lam (x * y)

/-- The algebraic identity for the good local factor. -/
private lemma recip_local_identity (lam x y c : ℂ)
    (hx : (1 - lam * x + x ^ 2) * (1 - lam * (-x) + (-x) ^ 2) ≠ 0)
    (hy : (1 - lam * y + y ^ 2) * (1 - lam * (-y) + (-y) ^ 2) ≠ 0) :
    (1 + c * ((((1 - lam * x + x ^ 2) * (1 - lam * y + y ^ 2))⁻¹ +
        ((1 - lam * (-x) + (-x) ^ 2) * (1 - lam * (-y) + (-y) ^ 2))⁻¹) / 2 - 1)) *
        recipT lam x y =
      1 + (c * (recipW lam x y - 1) + (1 - c) * (recipT lam x y - 1)) := by
  set a := 1 - lam * x + x ^ 2 with ha
  set a' := 1 - lam * (-x) + (-x) ^ 2 with ha'
  set b := 1 - lam * y + y ^ 2 with hb
  set b' := 1 - lam * (-y) + (-y) ^ 2 with hb'
  set K := (1 - x * y) * (1 - x ^ 2) * (1 - y ^ 2) * recipP lam (x * y) with hK
  have hT : recipT lam x y = K * (a * a' * (b * b')) := by
    rw [hK, ha, ha', hb, hb']; unfold recipT recipP; ring
  have hW : recipW lam x y = (a * b + a' * b') / 2 * K := by
    rw [hK, ha, ha', hb, hb']; unfold recipW; ring
  have hx1 : a ≠ 0 := left_ne_zero_of_mul hx
  have hx2 : a' ≠ 0 := right_ne_zero_of_mul hx
  have hy1 : b ≠ 0 := left_ne_zero_of_mul hy
  have hy2 : b' ≠ 0 := right_ne_zero_of_mul hy
  have hinv : ((a * b)⁻¹ + (a' * b')⁻¹) * (a * a' * (b * b')) = a * b + a' * b' := by
    clear_value a a' b b'
    field_simp
    ring
  have hE : (((a * b)⁻¹ + (a' * b')⁻¹) / 2) * recipT lam x y = recipW lam x y := by
    rw [hT, hW]
    linear_combination (K / 2) * hinv
  linear_combination c * hE

/-! ### The uniform bound for `𝒥_h` -/

/-- **Uniform bound for the square-pair residual.** If every prime dividing `q_h` lies in `S_g`,
then `𝒥_h(u, v)` is bounded on `Re u, Re v ≥ -1/8`, uniformly in the imaginary parts. -/
theorem squarePairResidual_norm_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hlev : ∀ p : ℕ, p.Prime → p ∣ level h → p ∈ badPrimes g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℂ, -1 / 8 ≤ u.re → -1 / 8 ≤ v.re →
      ‖squarePairResidual g h u v‖ ≤ C := by
  set b : {p : ℕ // p.Prime} → ℝ := fun p => 300000 * ((p : ℕ) : ℝ) ^ (-(1 + 4 * (1 / 16 : ℝ)))
  have hb : Summable b := (Nat.Primes.summable_rpow.2 (by norm_num)).mul_left _
  refine ⟨Real.exp (∑' p, b p), (Real.exp_pos _).le, fun u v hu hv => ?_⟩
  have hloc : ∀ p : {p : ℕ // p.Prime}, ‖squarePairLocalFactor g h p.1 u v - 1‖ ≤ b p := by
    intro p
    by_cases hpg : p.1 ∈ badPrimes g
    · simp only [squarePairLocalFactor, ite_eq_left hpg, sub_self, norm_zero]
      positivity
    · have hph : ¬ p.1 ∣ level h := fun hd => hpg (hlev p.1 p.2 hd)
      exact norm_squarePairLocalFactor_sub_one_le hRP g h (by norm_num) p.2 hpg hph (by linarith)
          (by linarith)
        (by norm_num)
  have hs : Summable fun p : {p : ℕ // p.Prime} => ‖squarePairLocalFactor g h p.1 u v - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hloc hb
  unfold squarePairResidual
  calc ‖∏' p : {p : ℕ // p.Prime}, squarePairLocalFactor g h p.1 u v‖
        ≤ Real.exp (∑' p : {p : ℕ // p.Prime}, ‖squarePairLocalFactor g h p.1 u v - 1‖) :=
        norm_tprod_le_exp (fun p : {p : ℕ // p.Prime} => squarePairLocalFactor g h p.1 u v) hs
    _ ≤ Real.exp (∑' p, b p) := Real.exp_le_exp.mpr (hs.tsum_le_tsum hloc hb)

/-! ### The absolute majorant of the square-pair series -/

theorem summable_isSquare_divisor_weight (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun N : ℕ => if IsSquare N then
      (N.divisors.card : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) else 0) := by
  obtain ⟨C, hC0, hC⟩ := SquarePair.card_divisors_le_rpow (δ / 6) (by linarith)
  set G : ℕ → ℝ := fun N => if IsSquare N then C ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ / 2) else 0
  have hG : Summable G := by
    have hinj : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective two_ne_zero
    refine (hinj.summable_iff (fun x hx => ?_)).mp ?_
    · simp only [G]
      rw [ite_eq_right]
      rintro ⟨r, hr⟩
      exact hx ⟨r, by simp only; rw [hr, sq]⟩
    · have hs : Summable (fun m : ℕ => C ^ 3 * (m : ℝ) ^ (-(1 + δ))) := by
        refine (Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 1 + δ)).mul_left (C ^ 3)
          |>.congr fun m => ?_
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
      refine hs.congr fun m => ?_
      simp only [Function.comp, G]
      rw [ite_eq_left ⟨m, sq m⟩, Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2; push_cast; ring
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) hG
  · split_ifs
    · positivity
    · exact le_rfl
  · simp only [G]
    split_ifs with hN
    · rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
        rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp
      have hd := hC N hNpos.ne'
      have hd0 : (0 : ℝ) ≤ (N.divisors.card : ℝ) := Nat.cast_nonneg _
      have hN1 : (0 : ℝ) < N := by exact_mod_cast hNpos
      calc (N.divisors.card : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ)
          ≤ (C * (N : ℝ) ^ (δ / 6)) ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
            gcongr
        _ = C ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (δ / 6)) 3, ← Real.rpow_mul hN1.le,
              mul_assoc, ← Real.rpow_add hN1]
            congr 2; push_cast; ring
    · exact le_rfl

/-- The pair majorant `𝟙_{n₁ n₂ = □} d(n₁) d(n₂) n₁^{-1/2-δ} n₂^{-1/2-δ}`. -/
noncomputable def pairMajorant (δ : ℝ) (n : ℕ × ℕ) : ℝ :=
  if IsSquare (n.1 * n.2) then
    (n.1.divisors.card : ℝ) * n.2.divisors.card * (n.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
      (n.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ)
  else 0

theorem pairMajorant_nonneg (δ : ℝ) (n : ℕ × ℕ) : 0 ≤ pairMajorant δ n := by
  unfold pairMajorant
  split_ifs
  · positivity
  · exact le_rfl

/-- **The square-pair majorant converges** for `δ > 0`. -/
theorem squarePair_majorant_summable {δ : ℝ} (hδ : 0 < δ) : Summable (pairMajorant δ) := by
  refine SquarePair.summable_pair_of_fiber _ (pairMajorant_nonneg δ)
    (fun k => by simp [pairMajorant]) (fun k => by simp [pairMajorant]) ?_
  refine Summable.of_nonneg_of_le (fun N => Finset.sum_nonneg fun x _ => pairMajorant_nonneg δ x)
    (fun N => ?_) (SquarePair.summable_isSquare_divisor_weight δ hδ)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hcard : N.divisorsAntidiagonal.card = N.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hterm : ∀ x ∈ N.divisorsAntidiagonal, pairMajorant δ x ≤
      (if IsSquare N then 1 else 0) * ((N.divisors.card : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ)) :=
          by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hxN, -⟩ := hx
    have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hxN; omega)
    have hx2 : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hxN; omega)
    have hd1 : (x.1.divisors.card : ℝ) ≤ N.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' ⟨x.2, hxN.symm⟩)
    have hd2 : (x.2.divisors.card : ℝ) ≤ N.divisors.card := by
      exact_mod_cast Finset.card_le_card
        (Nat.divisors_subset_of_dvd hN.ne' ⟨x.1, by rw [← hxN, mul_comm]⟩)
    have hNe : (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) =
        (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hxN]
    unfold pairMajorant
    rw [hxN]
    split_ifs
    · rw [hNe, one_mul]
      calc (x.1.divisors.card : ℝ) * x.2.divisors.card * (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
            (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ)
          ≤ (N.divisors.card : ℝ) * N.divisors.card * (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
            (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by gcongr
        _ = _ := by ring
    · simp
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  split_ifs <;> ring

/-! ### The symmetric-square `L`-function -/

/-- The local polynomial of `L(·, sym² h)` at a prime: degree at most four, constant term one, and
no zero in the open unit disc. -/
theorem exists_symmetricSquareLocalFactor_eq_inv_eval (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧ P.eval 0 = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) ∧
      ∀ s : ℂ, symmetricSquareLocalFactor h p s = (P.eval ((p : ℂ) ^ (-s)))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hroots := hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero h p hp
  unfold formParameter at hroots
  refine ⟨((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
    (geometricFrobeniusLift p)), ?_, ?_, fun z hz => hroots z hz, fun s => ?_⟩
  · unfold PadicLocalParameter.symSquareLocalPolynomial
    split_ifs with hinv
    · refine (Polynomial.reverse_natDegree_le _).trans ?_
      rw [LinearMap.charpoly_natDegree]
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
    · simp
  · have h0 := hroots 0 (by simp)
    revert h0
    unfold PadicLocalParameter.symSquareLocalPolynomial
    split_ifs with hinv
    · intro _
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
      exact (LinearMap.charpoly_monic _).leadingCoeff
    · simp
  · simp only [symmetricSquareLocalFactor, symmetricSquareLocalFactorOf, dite_eq_left hp]

/-- A polynomial with constant term one, of degree at most four and with no zero in the open unit
disc satisfies `‖P(X)‖ ≥ (1 - ‖X‖)⁴` for `‖X‖ < 1`. -/
theorem norm_eval_ge_one_sub_pow_four (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 4) (h0 : P.eval 0 =
    1)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - ‖X‖) ^ 4 ≤ ‖P.eval X‖ := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at h0
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have hr : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    exact hroots r hlt ((Polynomial.mem_roots hP0).mp hr)
  have hr0 : ∀ r ∈ P.roots, r ≠ 0 := fun r hr' h => by
    have := hr r hr'; rw [h, norm_zero] at this; linarith
  have heval : ∀ y : ℂ, P.eval y = P.leadingCoeff * (P.roots.map (fun r => y - r)).prod := by
    intro y
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl (fun r _ => ?_)
    simp
  have hform : P.eval X = (P.roots.map (fun r => 1 - X / r)).prod := by
    have e0 : (1 : ℂ) = P.leadingCoeff * (P.roots.map (fun r => 0 - r)).prod := by
      rw [← h0, heval 0]
    rw [heval X]
    have : (P.roots.map (fun r => 1 - X / r)) = P.roots.map (fun r => (X - r) / (0 - r)) := by
      refine Multiset.map_congr rfl (fun r hr' => ?_)
      have := hr0 r hr'
      field_simp; ring
    rw [this, Multiset.prod_map_div]
    have hd : (Multiset.map (fun r => 0 - r) P.roots).prod ≠ 0 := by
      intro h; rw [h, mul_zero] at e0; exact one_ne_zero e0
    rw [eq_div_iff hd]
    linear_combination (-(Multiset.map (fun r => X - r) P.roots).prod) * e0
  have hX0 : 0 ≤ 1 - ‖X‖ := by linarith
  have key : ∀ rs : Multiset ℂ, (∀ r ∈ rs, 1 ≤ ‖r‖) →
      (1 - ‖X‖) ^ Multiset.card rs ≤ ‖(rs.map (fun r => 1 - X / r)).prod‖ := by
    intro rs
    induction rs using Multiset.induction_on with
    | empty => intro _; simp
    | cons r rs ih =>
      intro hrs
      have h1 := ih (fun r' hr' => hrs r' (Multiset.mem_cons_of_mem hr'))
      have hr1 : 1 ≤ ‖r‖ := hrs r (Multiset.mem_cons_self r rs)
      have hxr : ‖X / r‖ ≤ ‖X‖ := by
        rw [norm_div]; exact div_le_self (norm_nonneg _) hr1
      have h2 : 1 - ‖X‖ ≤ ‖1 - X / r‖ := by
        have := norm_sub_norm_le (1 : ℂ) (X / r)
        rw [norm_one] at this; linarith
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
      calc (1 - ‖X‖) ^ Multiset.card rs * (1 - ‖X‖)
          ≤ ‖(rs.map (fun r => 1 - X / r)).prod‖ * ‖1 - X / r‖ :=
            mul_le_mul h1 h2 hX0 (norm_nonneg _)
        _ = ‖1 - X / r‖ * ‖(rs.map (fun r => 1 - X / r)).prod‖ := by ring
  have hcard : Multiset.card P.roots ≤ 4 := (Polynomial.card_roots' P).trans hdeg
  rw [hform]
  refine le_trans ?_ (key P.roots hr)
  exact pow_le_pow_of_le_one hX0 (by linarith [norm_nonneg X]) hcard

/-- **Euler bound**: `‖L(z, sym² h)‖ ≤ ‖ζ(Re z)‖⁴` for `Re z > 1`. -/
theorem symmetricSquareL_norm_le_zeta (hRP : RamanujanPetersson) (h : HolomorphicNewform) {z : ℂ}
    (hz : 1 < z.re) : ‖symmetricSquareL h z‖ ≤ ‖riemannZeta (z.re : ℂ)‖ ^ 4 := by
  have hL := (symmetricSquareL_hasProd_euler hRP h hz).norm
  have hZr : 1 < ((z.re : ℂ)).re := by simpa using hz
  have hZ := (riemannZeta_eulerProduct_hasProd hZr).norm
  -- the pointwise bound
  have hpt : ∀ p : Nat.Primes, ‖symmetricSquareLocalFactor h p z‖ ≤
      ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖ ^ 4 := by
    intro p
    obtain ⟨P, hdeg, h0, hroots, hP⟩ := SquarePair.exists_symmetricSquareLocalFactor_eq_inv_eval hRP
        h p p.2
    have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
    set x : ℝ := ((p : ℕ) : ℝ) ^ (-z.re) with hx
    have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hx0 : 0 < x := by positivity
    have hnX : ‖((p : ℕ) : ℂ) ^ (-z)‖ = x := by
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    have hge := norm_eval_ge_one_sub_pow_four P hdeg h0 hroots (X :=
        ((p : ℕ) : ℂ) ^ (-z)) (by rw [hnX]; exact hx1)
    rw [hnX] at hge
    have hreal : (1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ))) = ((1 - x : ℝ) : ℂ) := by
      rw [hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast; ring_nf
    rw [hP, hreal, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - x), inv_pow]
    exact inv_anti₀ (by positivity) hge
  refine hasProd_le_of_prod_le hL fun s => ?_
  -- partial products of the zeta factors are at most `‖ζ‖`
  have hpart : ∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖ ≤ ‖riemannZeta (z.re : ℂ)‖ := by
    set c : Nat.Primes → ℝ := fun p => ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖ with hcdef
    have hc1 : ∀ p, 1 ≤ c p := by
      intro p
      change (1 : ℝ) ≤ ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖
      have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
      set x : ℝ := ((p : ℕ) : ℝ) ^ (-z.re) with hx
      have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hx0 : 0 < x := by positivity
      have hreal : (1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ))) = ((1 - x : ℝ) : ℂ) := by
        rw [hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
        push_cast; ring_nf
      rw [hreal, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
    refine ge_of_tendsto hZ (Filter.eventually_ge_atTop s |>.mono fun t hst => ?_)
    change ∏ p ∈ s, c p ≤ ∏ p ∈ t, c p
    rw [← Finset.prod_sdiff hst]
    have h1 : 1 ≤ ∏ p ∈ t \ s, c p :=
      calc (1 : ℝ) = ∏ p ∈ t \ s, (1 : ℝ) := by simp
        _ ≤ ∏ p ∈ t \ s, c p := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => hc1 p
    have h0 : 0 ≤ ∏ p ∈ s, c p := Finset.prod_nonneg fun p _ => (zero_le_one.trans (hc1 p))
    nlinarith
  calc ∏ p ∈ s, ‖symmetricSquareLocalFactor h p z‖
      ≤ ∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖ ^ 4 :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hpt p
    _ = (∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(z.re : ℂ)))⁻¹‖) ^ 4 := Finset.prod_pow _ _ _
    _ ≤ ‖riemannZeta (z.re : ℂ)‖ ^ 4 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hpart 4

/-- `L(·, sym² h)` is entire. -/
theorem symmetricSquareL_differentiable (hRP : RamanujanPetersson) (h : HolomorphicNewform) :
    Differentiable ℂ (symmetricSquareL h) := by
  have hex : ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf formParameterSystem h f :=
    hRP.exists_isSymmetricSquareContinuation h
  unfold symmetricSquareL symmetricSquareLOf
  rw [dite_eq_left hex]
  exact hex.choose_spec.1

/-- **Polynomial growth just to the left and right of `Re z = 1`**: for `0 < r ≤ 1/8` and `ε > 0`,
`|L(σ+it, sym² h)| ≪ (1+|t|)^{6r+ε}` on `1 - 4r ≤ σ ≤ 1 + r` (convexity on the left of `1`,
`Zeta` on the right). -/
theorem symmetricSquareL_strip_growth (hRP : RamanujanPetersson) (h : HolomorphicNewform) {r ε : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 8) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 - 4 * r ≤ σ → σ ≤ 1 + r →
      ‖symmetricSquareL h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (6 * r + ε) := by
  obtain ⟨C₁, hC₁⟩ := hRP.exists_norm_symmetricSquareL_le h ε hε
  obtain ⟨c, hc, hzeta⟩ := ZetaNear1BndExact
  set C := max C₁ (c ^ 4) with hCdef
  have h₁ : ∀ σ t : ℝ, 1 - 4 * r ≤ σ → σ ≤ 1 →
      ‖symmetricSquareL h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (6 * r + ε) := by
    intro σ t hσ hσ'
    have hb := hC₁ σ t (by linarith) hσ'
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hexp : (1 + |t|) ^ (3 * (1 - σ) / 2 + ε) ≤ (1 + |t|) ^ (6 * r + ε) :=
      Real.rpow_le_rpow_of_exponent_le h1t (by linarith)
    calc _ ≤ C₁ * (1 + |t|) ^ (3 * (1 - σ) / 2 + ε) := hb
      _ ≤ C * (1 + |t|) ^ (6 * r + ε) := by
          gcongr
          exact le_max_left _ _
  have h₂ : ∀ σ t : ℝ, 1 < σ → σ ≤ 1 + 4 * r →
      ‖symmetricSquareL h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (σ - 1) ^ (-(4 : ℝ)) := by
    intro σ t hσ hσ'
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have hb := symmetricSquareL_norm_le_zeta hRP h (z := (σ : ℂ) + (t : ℂ) *
        I) (by rw [hre]; exact hσ)
    rw [hre] at hb
    have hz := hzeta σ ⟨hσ, by linarith⟩
    have hpos : 0 < σ - 1 := by linarith
    calc _ ≤ ‖riemannZeta (σ : ℂ)‖ ^ 4 := hb
      _ ≤ (c / (σ - 1)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz 4
      _ = c ^ 4 * (σ - 1) ^ (-(4 : ℝ)) := by
          rw [Real.rpow_neg hpos.le, div_pow, div_eq_mul_inv]
          norm_cast
      _ ≤ C * (σ - 1) ^ (-(4 : ℝ)) := by
          gcongr
          exact le_max_right _ _
  exact Zeta.exists_norm_le_of_rightOfOne_strip
    (SquarePair.symmetricSquareL_differentiable hRP h) hr hr' (by positivity) h₁ h₂

/-- The reciprocal local factors are bounded on `Re z ≥ 0`. -/
theorem symmetricSquareLocalFactor_inv_norm_le (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (p : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.re →
      ‖(symmetricSquareLocalFactor h p z)⁻¹‖ ≤ B := by
  by_cases hp : p.Prime
  · obtain ⟨P, -, -, -, hP⟩ := SquarePair.exists_symmetricSquareLocalFactor_eq_inv_eval hRP h p hp
    refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖,
      Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
    rw [hP, inv_inv, Polynomial.eval_eq_sum_range]
    have hX : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    calc ‖P.coeff i‖ * ‖(p : ℂ) ^ (-z)‖ ^ i ≤ ‖P.coeff i‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hX
      _ = ‖P.coeff i‖ := mul_one _
  · refine ⟨1, zero_le_one, fun z _ => ?_⟩
    simp [symmetricSquareLocalFactor, symmetricSquareLocalFactorOf, hp]

/-- The finite product of reciprocal local factors is bounded on `Re z ≥ 0`. -/
theorem prod_symmetricSquareLocalFactor_inv_norm_le (hRP : RamanujanPetersson)
    (h : HolomorphicNewform)
    (S : Finset ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.re →
      ‖∏ p ∈ S, (symmetricSquareLocalFactor h p z)⁻¹‖ ≤ B := by
  choose B hB0 hB using symmetricSquareLocalFactor_inv_norm_le hRP h
  refine ⟨∏ p ∈ S, B p, Finset.prod_nonneg fun p _ => hB0 p, fun z hz => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hB p z hz

/-- The reciprocal local factor `L_p(z, sym² h)⁻¹` is entire. -/
theorem symmetricSquareLocalFactor_inv_differentiable (h : HolomorphicNewform) (p : ℕ) :
    Differentiable ℂ (fun z => (symmetricSquareLocalFactor h p z)⁻¹) := by
  by_cases hp : p.Prime
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
    simp only [dite_eq_left hp, inv_inv]
    exact (Polynomial.differentiable _).comp (differentiable_neg.const_cpow (Or.inl hp0))
  · have he : (fun z => (symmetricSquareLocalFactor h p z)⁻¹) = fun _ => 1 := by
      funext z
      simp [symmetricSquareLocalFactor, symmetricSquareLocalFactorOf, hp]
    rw [he]
    exact differentiable_const _

/-- The deleted symmetric-square `L`-function is entire. -/
theorem deletedSymmetricSquareL_differentiable (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (S : Finset ℕ) : Differentiable ℂ (deletedSymmetricSquareL h S) := by
  have he : deletedSymmetricSquareL h S =
      fun s => symmetricSquareL h s * ∏ p ∈ S, (symmetricSquareLocalFactor h p s)⁻¹ := rfl
  rw [he]
  exact (SquarePair.symmetricSquareL_differentiable hRP h).mul
    (Differentiable.fun_finsetProd fun p _ =>
      SquarePair.symmetricSquareLocalFactor_inv_differentiable h p)

end SquarePair

end AnalyticRankExpDecay

end
