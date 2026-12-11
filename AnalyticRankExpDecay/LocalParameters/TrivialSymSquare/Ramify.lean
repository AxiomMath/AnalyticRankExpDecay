module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Wild

import Mathlib.Data.Nat.Choose.Dvd

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The Kummer element `B` is ramified (`p ≥ 5`)

Let `π = ζ - 1`, `k = (p + 1)/2` and `B` the Kummer element of `TrivialSymSquare/Wild`, a product
of the units `u_c = 1 + (ζ^c - 1)^k`. From `u_c ≡ 1 + c^k π^k` and Euler's criterion,
`B ≡ 1 + 2 [W_K : W_M] π^k` modulo higher powers of `π`, so `N(B - 1) = N(π)^k`; for the root
`β = B^{1/p}` this gives `N(β - 1)^p = N(π)^k`, the input of the total ramification of
`ℚ_p(π, β)` in `TrivialSymSquare/Tower`.

## Main results

* `belM`: the integer `M` with `B ≡ 1 + M π^k`.
* `spectralMulAlgNorm_belP_sub_one`: `N(B - 1) = N(π)^k`.
* `betaL`: the root `β = B^{1/p}`.
* `spectralMulAlgNorm_betaL_sub_one`: `N(β - 1)^p = N(π)^k`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

/-! ### `u_c ≡ 1 + c^k π^k` -/

lemma spectralMulAlgNorm_add_le (x y : 𝕃) : N (x + y) ≤ max (N x) (N y) :=
    isNonarchimedean_spectralMulAlgNorm x y

lemma spectralMulAlgNorm_natCast_le (n : ℕ) : N (n : 𝕃) ≤ 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] 𝕃), spectralMulAlgNorm_algebraMap]
  exact_mod_cast Padic.norm_int_le_one (p := p) n

lemma spectralMulAlgNorm_uniformizer_le_one : N (uniformizer (p := p)) ≤ 1 :=
    (spectralMulAlgNorm_uniformizer_lt_one (p := p)).le

lemma spectralMulAlgNorm_kummerUnit_approx (c : ZMod p) :
    N (kummerUnit c - 1 - (c.val : 𝕃) ^ halfUp p * uniformizer ^ halfUp p) ≤ N
        (uniformizer (p := p)) ^ (halfUp p + 1) := by
  set m := c.val
  set k := halfUp p
  set t : 𝕃 := ∑ l ∈ Finset.range m, zetaP (p := p) ^ l
  have ht : zetaP (p := p) ^ m - 1 = uniformizer * t := by
    rw [uniformizer, mul_comm, geom_sum_mul]
  have htm : N (t - m) ≤ N (uniformizer (p := p)) := by
    have : t - m = ∑ l ∈ Finset.range m, (zetaP (p := p) ^ l - 1) := by
      simp [t, Finset.sum_sub_distrib]
    rw [this]
    exact spectralMulAlgNorm_sum_le _ _ (apply_nonneg _ _) fun l _ =>
        spectralMulAlgNorm_zetaP_pow_sub_one_le l
  have ht1 : N t ≤ 1 := spectralMulAlgNorm_sum_le _ _ zero_le_one fun l _ => by
    rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) spectralMulAlgNorm_zetaP_le
  have hm1 : N (m : 𝕃) ≤ 1 := spectralMulAlgNorm_natCast_le m
  have hfac : t ^ k - (m : 𝕃) ^ k =
      (∑ i ∈ Finset.range k, t ^ i * (m : 𝕃) ^ (k - 1 - i)) * (t - m) := (geom_sum₂_mul t m k).symm
  have hsum : N (∑ i ∈ Finset.range k, t ^ i * (m : 𝕃) ^ (k - 1 - i)) ≤ 1 :=
    spectralMulAlgNorm_sum_le _ _ zero_le_one fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul (pow_le_one₀ (apply_nonneg _ _) ht1)
        (pow_le_one₀ (apply_nonneg _ _) hm1) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have heq : kummerUnit c - 1 - (m : 𝕃) ^ k * uniformizer ^ k = uniformizer ^ k *
      (t ^ k - (m : 𝕃) ^ k) := by
    rw [kummerUnit, ht]; ring
  rw [heq, hfac, map_mul, map_mul, map_pow, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc N (∑ i ∈ Finset.range k, t ^ i * (m : 𝕃) ^ (k - 1 - i)) * N (t - m)
      ≤ 1 * N (uniformizer (p := p)) := mul_le_mul hsum htm (apply_nonneg _ _) zero_le_one
    _ = N uniformizer := one_mul _

/-! ### Expansion of products -/

lemma spectralMulAlgNorm_pow_one_add_approx {y : 𝕃} {r : ℝ} (hr1 : r ≤ 1) (hy : N y ≤ r) (n : ℕ) :
    N ((1 + y) ^ n - 1 - n * y) ≤ r ^ 2 := by
  have hy1 : N (1 + y) ≤ 1 :=
      (spectralMulAlgNorm_add_le _ _).trans (max_le (by simp) (hy.trans hr1))
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, CharP.cast_eq_zero, zero_mul, map_zero, ge_iff_le]
    positivity
  | succ n ih =>
    have e : (1 + y) ^ (n + 1) - 1 - ((n + 1 : ℕ) : 𝕃) * y =
        (1 + y) * ((1 + y) ^ n - 1 - n * y) + n * y ^ 2 := by push_cast; ring
    rw [e]
    refine (spectralMulAlgNorm_add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc N (1 + y) * N ((1 + y) ^ n - 1 - n * y) ≤ 1 * r ^ 2 :=
            mul_le_mul hy1 ih (apply_nonneg _ _) zero_le_one
        _ = r ^ 2 := one_mul _
    · rw [map_mul, map_pow]
      calc N (n : 𝕃) * N y ^ 2 ≤ 1 * r ^ 2 :=
            mul_le_mul (spectralMulAlgNorm_natCast_le n) (pow_le_pow_left₀ (apply_nonneg _ _) hy 2)
                (by positivity)
              zero_le_one
        _ = r ^ 2 := one_mul _

lemma spectralMulAlgNorm_mul_approx {A B a b : 𝕃} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : N (A - 1 - a) ≤ r ^ 2) (ha : N a ≤ r) (hB : N (B - 1 - b) ≤ r ^ 2) (hb : N b ≤ r) :
    N (A * B - 1 - (a + b)) ≤ r ^ 2 := by
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hB1 : N B ≤ 1 := by
    have : B = (B - 1 - b) + (1 + b) := by ring
    rw [this]
    refine (spectralMulAlgNorm_add_le _ _).trans (max_le (hB.trans hr2) ?_)
    exact (spectralMulAlgNorm_add_le _ _).trans (max_le (by simp) (hb.trans hr1))
  have ha1 : N (1 + a) ≤ 1 :=
      (spectralMulAlgNorm_add_le _ _).trans (max_le (by simp) (ha.trans hr1))
  have e : A * B - 1 - (a + b) = (A - 1 - a) * B + ((1 + a) * (B - 1 - b) + a * b) := by ring
  rw [e]
  refine (spectralMulAlgNorm_add_le _ _).trans
      (max_le ?_ ((spectralMulAlgNorm_add_le _ _).trans (max_le ?_ ?_)))
  · rw [map_mul]
    calc N (A - 1 - a) * N B ≤ r ^ 2 * 1 := mul_le_mul hA hB1 (apply_nonneg _ _) (by positivity)
      _ = r ^ 2 := mul_one _
  · rw [map_mul]
    calc N (1 + a) * N (B - 1 - b) ≤ 1 * r ^ 2 := mul_le_mul ha1 hB (apply_nonneg _ _) zero_le_one
      _ = r ^ 2 := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul ha hb (apply_nonneg _ _) hr0

lemma spectralMulAlgNorm_prod_approx {ι : Type*} (S : Finset ι) (A a : ι → 𝕃) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1)
    (hA : ∀ i ∈ S, N (A i - 1 - a i) ≤ r ^ 2) (ha : ∀ i ∈ S, N (a i) ≤ r) :
    N (∏ i ∈ S, A i - 1 - ∑ i ∈ S, a i) ≤ r ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, map_zero]
    positivity
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hsum : N (∑ i ∈ S, a i) ≤ r :=
      spectralMulAlgNorm_sum_le _ _ hr0 fun i hi => ha i (Finset.mem_insert_of_mem hi)
    exact spectralMulAlgNorm_mul_approx hr0 hr1 (hA j (Finset.mem_insert_self j S))
      (ha j (Finset.mem_insert_self j S))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha i (Finset.mem_insert_of_mem hi)))
      hsum

/-! ### The approximation of `B` -/

lemma spectralMulAlgNorm_uniformizer_pos : 0 < N (uniformizer (p := p)) := by
  have hr := spectralMulAlgNorm_uniformizer_pow (p := p)
  rcases (apply_nonneg N (uniformizer (p := p))).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, zero_pow (by have := hp.out.two_le; omega)] at hr
    have : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
    linarith

lemma spectralMulAlgNorm_kummerUnit_sub_one_le (c : ZMod p) : N (kummerUnit c - 1) ≤ N
    (uniformizer (p := p)) ^ halfUp p := by
  rw [kummerUnit, add_sub_cancel_left, map_pow]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (spectralMulAlgNorm_zetaP_pow_sub_one_le _) _

/-- The integer `M = ∑_q (c_q⁻¹ c_q^k + (-(ω(s)c_q)⁻¹)(ω(s)c_q)^k)`. -/
noncomputable def belM (s : weilGroup p) : ℕ :=
  ∑ q : weilK (p := p) ⧸ weilM (p := p),
    (cosetExpInv q * (((cosetUnit q : (ZMod p)ˣ) : ZMod p).val) ^ halfUp p +
      cosetExpNeg s q * (((omegaG (s : G) * cosetUnit q : (ZMod p)ˣ) : ZMod p).val) ^ halfUp p)

lemma spectralMulAlgNorm_belP_approx (s : weilGroup p) :
    N (belP s - 1 - (belM s : 𝕃) * uniformizer ^ halfUp p) ≤ N (uniformizer (p := p)) ^
        (halfUp p + 1) := by
  set k := halfUp p
  set r := N (uniformizer (p := p)) ^ k
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (apply_nonneg _ _) spectralMulAlgNorm_uniformizer_le_one
  have hr2 : r ^ 2 ≤ N (uniformizer (p := p)) ^ (k + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (apply_nonneg _ _) spectralMulAlgNorm_uniformizer_le_one
        (by have := halfUp_pos (p := p); omega)
  set c1 : weilK (p := p) ⧸ weilM (p := p) → ZMod p := fun q => ((cosetUnit q : (ZMod p)ˣ) : ZMod p)
  set c2 : weilK (p := p) ⧸ weilM (p := p) → ZMod p :=
    fun q => ((omegaG (s : G) * cosetUnit q : (ZMod p)ˣ) : ZMod p)
  set a : weilK (p := p) ⧸ weilM (p := p) → 𝕃 :=
    fun q => (cosetExpInv q : 𝕃) * (kummerUnit (c1 q) - 1) + (cosetExpNeg s q : 𝕃) *
        (kummerUnit (c2 q) - 1)
  have hny : ∀ (n : ℕ) (c : ZMod p), N ((n : 𝕃) * (kummerUnit c - 1)) ≤ r := fun n c => by
    rw [map_mul]
    calc N (n : 𝕃) * N (kummerUnit c - 1) ≤ 1 * r :=
          mul_le_mul (spectralMulAlgNorm_natCast_le n) (spectralMulAlgNorm_kummerUnit_sub_one_le c)
              (apply_nonneg _ _) zero_le_one
      _ = r := one_mul _
  have hpow : ∀ (n : ℕ) (c : ZMod p), N (kummerUnit c ^ n - 1 - (n : 𝕃) * (kummerUnit c - 1)) ≤ r ^
      2 :=
    fun n c => by
      have :=
          spectralMulAlgNorm_pow_one_add_approx hr1 (spectralMulAlgNorm_kummerUnit_sub_one_le c) n
      rwa [add_sub_cancel] at this
  have h1 : N (belP s - 1 - ∑ q, a q) ≤ r ^ 2 := by
    refine spectralMulAlgNorm_prod_approx _ _ _ hr0 hr1 (fun q _ => ?_) (fun q _ => ?_)
    · exact spectralMulAlgNorm_mul_approx hr0 hr1 (hpow _ _) (hny _ _) (hpow _ _) (hny _ _)
    · exact (spectralMulAlgNorm_add_le _ _).trans (max_le (hny _ _) (hny _ _))
  have h2 : N (∑ q, a q - (belM s : 𝕃) * uniformizer ^ k) ≤ N (uniformizer (p := p)) ^ (k + 1) := by
    have e : ∑ q, a q - (belM s : 𝕃) * uniformizer ^ k = ∑ q,
        ((cosetExpInv q : 𝕃) * (kummerUnit (c1 q) - 1 - ((c1 q).val : 𝕃) ^ k * uniformizer ^ k) +
          (cosetExpNeg s q : 𝕃) *
              (kummerUnit (c2 q) - 1 - ((c2 q).val : 𝕃) ^ k * uniformizer ^ k)) := by
      rw [belM]; push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [a, c1, c2, k, Units.val_mul]; ring
    rw [e]
    refine spectralMulAlgNorm_sum_le _ _ (by positivity) fun q _ =>
                                              (spectralMulAlgNorm_add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc N (cosetExpInv q : 𝕃) * N
             (kummerUnit (c1 q) - 1 - ((c1 q).val : 𝕃) ^ k * uniformizer ^ k)
          ≤ 1 * N (uniformizer (p := p)) ^ (k + 1) :=
            mul_le_mul (spectralMulAlgNorm_natCast_le _) (spectralMulAlgNorm_kummerUnit_approx _)
                (apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    · rw [map_mul]
      calc N (cosetExpNeg s q : 𝕃) * N
             (kummerUnit (c2 q) - 1 - ((c2 q).val : 𝕃) ^ k * uniformizer ^ k)
          ≤ 1 * N (uniformizer (p := p)) ^ (k + 1) :=
            mul_le_mul (spectralMulAlgNorm_natCast_le _) (spectralMulAlgNorm_kummerUnit_approx _)
                (apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
  have e : belP s - 1 - (belM s : 𝕃) * uniformizer ^ k =
      (belP s - 1 - ∑ q, a q) + (∑ q, a q - (belM s : 𝕃) * uniformizer ^ k) := by ring
  rw [e]
  exact (spectralMulAlgNorm_add_le _ _).trans (max_le (h1.trans hr2) h2)

/-! ### `M ≡ 2 [W_K : W_M] (mod p)` -/

lemma card_quot_pos : 0 < Fintype.card (weilK (p := p) ⧸ weilM (p := p)) := Fintype.card_pos

lemma card_quot_le : Fintype.card (weilK (p := p) ⧸ weilM (p := p)) ≤ p - 1 := by
  rw [← ZMod.card_units p]
  exact Fintype.card_le_of_injective _ (QuotientGroup.kerLift_injective _)

lemma quadraticChar_cosetUnit (q : weilK (p := p) ⧸ weilM (p := p)) :
    quadraticChar (ZMod p) ((cosetUnit q : (ZMod p)ˣ) : ZMod p) = 1 := by
  have h : epsW ((q.out : weilK (p := p)) : weilGroup p) = 1 := q.out.2
  have := congrArg (fun u : ℤˣ => (u : ℤ)) h
  simpa [epsW, epsG, MulChar.coe_toUnitHom, cosetUnit] using this

lemma quadraticChar_omega_s {s : weilGroup p} (hs : epsG (s : G) = -1) :
    quadraticChar (ZMod p) ((omegaG (s : G) : (ZMod p)ˣ) : ZMod p) = -1 := by
  have := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simpa [epsG, MulChar.coe_toUnitHom] using this

lemma halfUp_eq (hp2 : p ≠ 2) : halfUp p = p / 2 + 1 := by
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
  unfold halfUp; omega

lemma unit_inv_mul_pow (hp2 : p ≠ 2) (c : (ZMod p)ˣ) :
    ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p) ^ halfUp p =
      (quadraticChar (ZMod p) (c : ZMod p) : ZMod p) := by
  rw [quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; exact hp2), ZMod.card,
    halfUp_eq hp2, pow_succ, ← mul_assoc, mul_comm _ (_ ^ _), mul_assoc, Units.inv_mul, mul_one]

lemma belM_term (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1)
    (q : weilK (p := p) ⧸ weilM (p := p)) :
    ((cosetExpInv q * (((cosetUnit q : (ZMod p)ˣ) : ZMod p).val) ^ halfUp p +
      cosetExpNeg s q * (((omegaG (s : G) * cosetUnit q : (ZMod p)ˣ) : ZMod p).val) ^ halfUp p :
          ℕ) : ZMod p) = 2 := by
  have h2 := unit_inv_mul_pow hp2 (omegaG (s : G) * cosetUnit q)
  rw [Units.val_mul] at h2
  push_cast
  rw [cosetExpInv, cosetExpNeg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, unit_inv_mul_pow hp2, neg_mul, h2, map_mul, quadraticChar_cosetUnit,
    quadraticChar_omega_s hs]
  norm_num

lemma belM_cast (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    (belM s : ZMod p) = 2 * Fintype.card (weilK (p := p) ⧸ weilM (p := p)) := by
  rw [belM, Nat.cast_sum, Finset.sum_congr rfl (fun q _ => belM_term hp2 hs q), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma belM_not_dvd (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) : ¬ p ∣ belM s := by
  intro h
  have h0 : (belM s : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [belM_cast hp2 hs] at h0
  have h1 : ((2 * Fintype.card (weilK (p := p) ⧸ weilM (p := p)) : ℕ) : ZMod p) = 0 := by
    push_cast; exact h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  rcases (Nat.Prime.dvd_mul hp.out).mp h1 with h2 | h2
  · have := Nat.le_of_dvd (by norm_num) h2
    have := hp.out.two_le
    omega
  · have := Nat.le_of_dvd (card_quot_pos (p := p)) h2
    have := card_quot_le (p := p)
    have := hp.out.pos
    omega

lemma spectralMulAlgNorm_belM (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    N ((belM s : ℕ) : 𝕃) = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] 𝕃), spectralMulAlgNorm_algebraMap]
  have hle : ‖((belM s : ℕ) : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) _
  refine le_antisymm hle (not_lt.mp fun h => belM_not_dvd hp2 hs ?_)
  have := (Padic.norm_intCast_lt_one_iff (p := p) (k := (belM s : ℤ))).mp (by exact_mod_cast h)
  exact_mod_cast this

/-- **`N(B - 1) = N(π)^k`.** -/
theorem spectralMulAlgNorm_belP_sub_one (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    N (belP s - 1) = N (uniformizer (p := p)) ^ halfUp p := by
  have hmain : N ((belM s : 𝕃) * uniformizer ^ halfUp p) = N (uniformizer (p := p)) ^ halfUp p := by
    rw [map_mul, spectralMulAlgNorm_belM hp2 hs, one_mul, map_pow]
  have hlt : N (uniformizer (p := p)) ^ (halfUp p + 1) < N (uniformizer (p := p)) ^ halfUp p :=
    pow_lt_pow_right_of_lt_one₀ spectralMulAlgNorm_uniformizer_pos
        spectralMulAlgNorm_uniformizer_lt_one (Nat.lt_succ_self _)
  have e : belP s - 1 = (belM s : 𝕃) * uniformizer ^ halfUp p +
      (belP s - 1 - (belM s : 𝕃) * uniformizer ^ halfUp p) := by
    ring
  rw [e, isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt spectralMulAlgNorm_neg
    (by rw [hmain]; exact (spectralMulAlgNorm_belP_approx s).trans_lt hlt), hmain]

/-! ### The Kummer root `β = B^{1/p}` -/

omit hp in
lemma halfUp_lt (hp5 : 5 ≤ p) : halfUp p < p - 1 := by unfold halfUp; omega

omit hp in
lemma halfUp_lt_p (hp5 : 5 ≤ p) : halfUp p < p := by unfold halfUp; omega

lemma spectralMulAlgNorm_belP (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) : N
    (belP s) = 1 := by
  have h1 : N (belP s - 1) < N (1 : 𝕃) := by
    rw [spectralMulAlgNorm_belP_sub_one hp2 hs, map_one]
    exact pow_lt_one₀ (apply_nonneg _ _) spectralMulAlgNorm_uniformizer_lt_one halfUp_pos.ne'
  have e : belP s = 1 + (belP s - 1) := by ring
  rw [e, isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt spectralMulAlgNorm_neg h1, map_one]

/-- `β = B^{1/p}`. -/
noncomputable def betaL (s : weilGroup p) : 𝕃 := kumRoot (belP s)

lemma spectralMulAlgNorm_betaL (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) : N
    (betaL s) = 1 := by
  have h := congrArg N (kumRoot_pow (p := p) (belP s))
  rw [map_pow, spectralMulAlgNorm_belP hp2 hs] at h
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hp.out.ne_zero).mp h

lemma spectralMulAlgNorm_choose_le {l : ℕ} (hl0 : l ≠ 0) (hlp : l < p) : N ((p.choose l : ℕ) : 𝕃) ≤
    (p : ℝ)⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out hl0 hlp
  rw [hm, Nat.cast_mul, map_mul, norm_natCast_p]
  calc (p : ℝ)⁻¹ * N (m : 𝕃) ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (spectralMulAlgNorm_natCast_le m) (by positivity)
    _ = (p : ℝ)⁻¹ := mul_one _

/-- **`N(β - 1)^p = N(π)^k`.** -/
theorem spectralMulAlgNorm_betaL_sub_one (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    N (betaL s - 1) ^ p = N (uniformizer (p := p)) ^ halfUp p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, hxdef⟩ : ∃ x, x = betaL s - 1 := ⟨_, rfl⟩
  rw [← hxdef]
  have hx1 : N x ≤ 1 := by
    rw [hxdef, sub_eq_add_neg]
    exact (spectralMulAlgNorm_add_le _ _).trans
        (max_le (spectralMulAlgNorm_betaL hp2 hs).le (by rw [spectralMulAlgNorm_neg, map_one]))
  obtain ⟨S, hSdef⟩ :
      ∃ S : 𝕃, S = ∑ l ∈ Finset.range (p - 1), x ^ (l + 1) * (p.choose (l + 1) : 𝕃) :=
    ⟨_, rfl⟩
  have hw : belP s - 1 = x ^ p + S := by
    have h1 : belP s = (x + 1) ^ p := by
      rw [hxdef, sub_add_cancel]; exact (kumRoot_pow _).symm
    have hrange : Finset.range p = Finset.range (p - 1 + 1) := by
      congr 1; have := hp.out.pos; omega
    rw [h1, add_pow, Finset.sum_range_succ, hrange, Finset.sum_range_succ', hSdef]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right]
    abel
  have hR : (p : ℝ)⁻¹ < N (uniformizer (p := p)) ^ halfUp p := by
    rw [← spectralMulAlgNorm_uniformizer_pow]
    exact pow_lt_pow_right_of_lt_one₀ spectralMulAlgNorm_uniformizer_pos
        spectralMulAlgNorm_uniformizer_lt_one (halfUp_lt hp5)
  have hNw : N (x ^ p + S) = N (uniformizer (p := p)) ^ halfUp p := by
    rw [← hw]; exact spectralMulAlgNorm_belP_sub_one hp2 hs
  have hS : N S ≤ (p : ℝ)⁻¹ := by
    rw [hSdef]
    refine spectralMulAlgNorm_sum_le _ _ (by positivity) fun l hl => ?_
    rw [map_mul, map_pow]
    have hl' : l + 1 < p := by have := Finset.mem_range.mp hl; omega
    calc N x ^ (l + 1) * N ((p.choose (l + 1) : ℕ) : 𝕃) ≤ 1 * (p : ℝ)⁻¹ :=
          mul_le_mul (pow_le_one₀ (apply_nonneg _ _) hx1)
              (spectralMulAlgNorm_choose_le (by omega) hl')
            (apply_nonneg _ _) zero_le_one
      _ = (p : ℝ)⁻¹ := one_mul _
  by_cases hlt : N S < N (x ^ p)
  · rw [← map_pow, ← hNw, isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt
      spectralMulAlgNorm_neg hlt]
  · push Not at hlt
    have : N (uniformizer (p := p)) ^ halfUp p ≤ (p : ℝ)⁻¹ := by
      rw [← hNw]; exact (spectralMulAlgNorm_add_le _ _).trans (max_le (hlt.trans hS) hS)
    linarith

/-! ### Norm arithmetic in `ℚ_p(π, β)` -/

lemma tower_norm_pow (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) {c : ℚ_[p]}
    (hc : c ≠ 0) (i j : ℕ) :
    (‖c‖ * N (uniformizer (p := p)) ^ i * N (betaL s - 1) ^ j) ^ (p * (p - 1)) =
      (p : ℝ) ^ (-(c.valuation * (p * (p - 1) : ℕ) + (i * p + halfUp p * j : ℕ) : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hr := spectralMulAlgNorm_uniformizer_pow (p := p)
  have ht := spectralMulAlgNorm_betaL_sub_one hp5 hs
  have e1 : (N (uniformizer (p := p)) ^ i) ^ (p * (p - 1)) = ((p : ℝ)⁻¹) ^ (i * p) := by
    rw [← hr, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (N (betaL s - 1) ^ j) ^ (p * (p - 1)) = ((p : ℝ)⁻¹) ^ (halfUp p * j) := by
    rw [← pow_mul, show j * (p * (p - 1)) = (p * (j * (p - 1))) by ring, pow_mul, ht, ← pow_mul,
      ← hr, ← pow_mul]
    ring_nf
  rw [mul_pow, mul_pow, e1, e2, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul,
    ← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add₀ hp0, ← zpow_add₀ hp0]
  congr 1; push_cast; ring

lemma not_p_dvd_halfUp (hp5 : 5 ≤ p) : ¬ (p : ℤ) ∣ (halfUp p : ℤ) := by
  intro h
  have h' : p ∣ halfUp p := by exact_mod_cast h
  have := Nat.le_of_dvd halfUp_pos h'
  have := halfUp_lt_p hp5
  omega

lemma tower_norm_inj (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) {c c' : ℚ_[p]}
    (hc : c ≠ 0) (hc' : c' ≠ 0) {i i' j j' : ℕ} (hj : j < p) (hj' : j' < p)
    (h : ‖c‖ * N (uniformizer (p := p)) ^ i * N (betaL s - 1) ^ j =
      ‖c'‖ * N (uniformizer (p := p)) ^ i' * N (betaL s - 1) ^ j') : j = j' := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 := congrArg (· ^ (p * (p - 1))) h
  rw [tower_norm_pow hp5 hs hc, tower_norm_pow hp5 hs hc'] at h2
  have h3 := zpow_right_injective₀ hp0 hp1.ne' h2
  have h4 : (p : ℤ) ∣ (halfUp p : ℤ) * ((j : ℤ) - j') := by
    refine ⟨c'.valuation * (p - 1) - c.valuation * (p - 1) + i' - i, ?_⟩
    have hp1' : 1 ≤ p := hp.out.one_lt.le
    push_cast [Nat.cast_sub hp1'] at h3
    linear_combination (-1 : ℤ) * h3
  rcases (Int.Prime.dvd_mul' hp.out h4) with h5 | h5
  · exact absurd h5 (not_p_dvd_halfUp hp5)
  · have h6 : |(j : ℤ) - j'| < p := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h5 h6
    omega

lemma tower_norm_ne_one (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) {c : ℚ_[p]}
    (hc : c ≠ 0) {i j : ℕ} (hj : j < p) (hj0 : j ≠ 0) :
    ‖c‖ * N (uniformizer (p := p)) ^ i * N (betaL s - 1) ^ j ≠ 1 := by
  intro h
  have := tower_norm_inj hp5 hs (i' := 0) (j' := 0) hc one_ne_zero hj hp.out.pos
    (by rw [h, norm_one, pow_zero, pow_zero, mul_one, mul_one])
  exact hj0 this


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
