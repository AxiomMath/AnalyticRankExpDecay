module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Cyclo
public import AnalyticRankExpDecay.LocalParameters.WeilGroup

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The tame part for odd `p`: `i`, `γ = √d` and their Galois action

For an odd prime `p = 2m + 1` we fix `i = √-1` and a square root `γ` of the Gauss sum `d` in
`ℚ̄_p`. Since the Frobenius acts on `i` as `i ↦ i^p`, an element `w` of the Weil group acts by
`w(i) = (-1)^{m·deg w} i`; an inertia element `s` with `ε(s) = -1` sends `γ` to `±iγ`.

## Main results

* `halfDown`, `sqrtNegOne`, `gammaL`: `m = (p - 1)/2`, `i` and `γ`.
* `galois_sqrtNegOne_frob`: `w(i) = (-1)^{m·deg w} i`.
* `galois_gammaL_of_eps`, `galois_gammaL_of_eps_neg`: `σ γ = ±γ` if `ε(σ) = 1` and `σ γ = ±iγ`
  if `ε(σ) = -1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

/-- `m = (p - 1)/2`. -/
def halfDown (p : ℕ) : ℕ := p / 2

lemma p_eq_halfDown (hp2 : p ≠ 2) : p = 2 * halfDown p + 1 := by
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
  unfold halfDown; omega

/-! ### `i` -/

lemma exists_sqrtNegOne : ∃ x : 𝕃, x ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `i`, a square root of `-1`. -/
noncomputable def sqrtNegOne : 𝕃 := (exists_sqrtNegOne (p := p)).choose

lemma sqrtNegOne_sq : sqrtNegOne (p := p) ^ 2 = -1 := (exists_sqrtNegOne (p := p)).choose_spec

lemma galois_sqrtNegOne (σ : G) : σ sqrtNegOne = sqrtNegOne (p := p) ∨ σ sqrtNegOne = -sqrtNegOne
    (p := p) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]

lemma isIntegral_sqrtNegOne : IsIntegral ℤ_[p] (sqrtNegOne (p := p)) :=
  ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by norm_num), by rw [← aeval_def]; simp [sqrtNegOne_sq]⟩

/-- `i` as an integer. -/
noncomputable def integralSqrtNegOne : PadicIntegers p := ⟨sqrtNegOne, isIntegral_sqrtNegOne⟩

lemma sqrtNegOne_pow_p_pow (hp2 : p ≠ 2) (k : ℕ) :
    sqrtNegOne (p := p) ^ (p ^ k) = (-1) ^ (halfDown p * k) * sqrtNegOne := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hip : sqrtNegOne (p := p) ^ p = (-1) ^ halfDown p * sqrtNegOne := by
      have key : ∀ n, n = 2 * halfDown p + 1 → sqrtNegOne (p := p) ^ n = (-1) ^ halfDown p *
          sqrtNegOne := by
        intro n hn; subst hn; rw [pow_succ, pow_mul, sqrtNegOne_sq]
      exact key p (p_eq_halfDown hp2)
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    calc sqrtNegOne (p := p) ^ (p ^ (k + 1)) = (sqrtNegOne ^ (p ^ k)) ^ p := by
           rw [pow_succ, pow_mul]
      _ = ((-1) ^ (halfDown p * k)) ^ p * sqrtNegOne ^ p := by rw [ih, mul_pow]
      _ = (-1) ^ (halfDown p * (k + 1)) * sqrtNegOne := by
        rw [hip, ← pow_mul, mul_comm (halfDown p * k) p, pow_mul, hodd.neg_one_pow, mul_add,
            mul_one,
          pow_add]
        ring

lemma spectralMulAlgNorm_two_eq_one (hp2 : p ≠ 2) : N (2 : 𝕃) = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[p] 𝕃) 2, spectralMulAlgNorm_algebraMap]
  have hle : ‖(2 : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) 2
  refine le_antisymm hle (not_lt.mp fun h => ?_)
  have h2 := (Padic.norm_intCast_lt_one_iff (p := p) (k := 2)).mp (by exact_mod_cast h)
  have : p ∣ 2 := by exact_mod_cast h2
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
  exact hp2 this

lemma spectralMulAlgNorm_sqrtNegOne : N (sqrtNegOne (p := p)) = 1 := by
  have h := congrArg N (sqrtNegOne_sq (p := p))
  rw [map_pow, map_neg_eq_map, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero).mp h

lemma sign_eq_of_lt (hp2 : p ≠ 2) {u v : 𝕃} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h : N (u * sqrtNegOne - v * sqrtNegOne) < 1) : u = v := by
  by_contra hne
  have h2 : u * sqrtNegOne - v * sqrtNegOne = 2 * sqrtNegOne ∨ u * sqrtNegOne - v * sqrtNegOne =
      -(2 * sqrtNegOne) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · left; ring
    · right; ring
    · exact absurd rfl hne
  have hN : N (u * sqrtNegOne - v * sqrtNegOne) = 1 := by
    rcases h2 with h2 | h2 <;> rw [h2]
    · rw [map_mul, spectralMulAlgNorm_two_eq_one hp2, spectralMulAlgNorm_sqrtNegOne, one_mul]
    · rw [map_neg_eq_map, map_mul, spectralMulAlgNorm_two_eq_one hp2, spectralMulAlgNorm_sqrtNegOne,
        one_mul]
  linarith

/-- **`w(i) = (-1)^{m·deg w} i`.** -/
theorem galois_sqrtNegOne_frob (hp2 : p ≠ 2) (w : weilGroup p) :
    (w : G) sqrtNegOne = (-1 : 𝕃) ^ ((halfDown p : ℤ) * frobDegree w) * sqrtNegOne := by
  obtain ⟨a, b, hab, hrel⟩ := hasFrobeniusDegree_frobDegree w
  have hrel' := hrel integralSqrtNegOne
  set mk := Ideal.Quotient.mk (padicMaximalIdeal p)
  obtain ⟨u, hu, hwu⟩ : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧ (w : G) sqrtNegOne = u * sqrtNegOne := by
    rcases galois_sqrtNegOne (w : G) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hodd : Odd (p ^ a) := Odd.pow (hp.out.odd_of_ne_two hp2)
  have hu3 : u ^ (p ^ a) = u := by
    rcases hu with rfl | rfl
    · simp
    · exact hodd.neg_one_pow
  have hL :
      ((galoisOnIntegers (w : G) integralSqrtNegOne) ^ (p ^ a) - integralSqrtNegOne ^ (p ^ b) :
      PadicIntegers p).val =
      (u * (-1) ^ (halfDown p * a)) * sqrtNegOne - ((-1) ^ (halfDown p * b)) * sqrtNegOne := by
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    change ((w : G) sqrtNegOne) ^ (p ^ a) - sqrtNegOne ^ (p ^ b) = _
    rw [hwu, mul_pow, hu3, sqrtNegOne_pow_p_pow hp2, sqrtNegOne_pow_p_pow hp2]
    ring
  have hmem : (galoisOnIntegers (w : G) integralSqrtNegOne) ^ (p ^ a) - integralSqrtNegOne ^
      (p ^ b) ∈ padicMaximalIdeal p := by
    rw [← Ideal.Quotient.eq]
    rw [← mk.map_pow, ← mk.map_pow] at hrel'
    exact hrel'
  have hlt := (mem_padicMaximalIdeal_iff _).mp hmem
  rw [hL] at hlt
  have hsgn : u * (-1) ^ (halfDown p * a) = (-1) ^ (halfDown p * b) := by
    refine sign_eq_of_lt hp2 ?_ ?_ hlt
    · rcases hu with rfl | rfl <;> rcases neg_one_pow_eq_or 𝕃 (halfDown p * a) with h | h <;>
        rw [h] <;> simp
    · exact neg_one_pow_eq_or 𝕃 _
  rw [hwu, ← hab]
  congr 1
  have hsq : ((-1 : 𝕃) ^ (halfDown p * a)) * (-1) ^ (halfDown p * a) = 1 := by
    rw [← mul_pow]; norm_num
  have hu' : u = (-1) ^ (halfDown p * b) * (-1) ^ (halfDown p * a) := by
    calc u = u * ((-1) ^ (halfDown p * a) * (-1) ^ (halfDown p * a)) := by rw [hsq, mul_one]
      _ = _ := by rw [← mul_assoc, hsgn]
  rw [hu', mul_sub, zpow_sub₀ (by norm_num), ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast,
    zpow_natCast, div_eq_mul_inv]
  congr 1
  rcases neg_one_pow_eq_or 𝕃 (halfDown p * a) with h | h <;> rw [h] <;> norm_num

lemma galois_sqrtNegOne_of_inertia (hp2 : p ≠ 2) {w : weilGroup p} (hw : IsPadicInertia (w : G)) :
    (w : G) sqrtNegOne = sqrtNegOne (p := p) := by
  rw [galois_sqrtNegOne_frob hp2, frobDegree_of_isPadicInertia hw, mul_zero, zpow_zero, one_mul]

/-! ### `γ = √d` -/

lemma exists_gammaL : ∃ x : 𝕃, x ^ 2 = quadGaussSum (p := p) :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `γ`, a square root of the Gauss sum `d`. -/
noncomputable def gammaL : 𝕃 := (exists_gammaL (p := p)).choose

lemma gammaL_sq : gammaL (p := p) ^ 2 = quadGaussSum := (exists_gammaL (p := p)).choose_spec

lemma gammaL_ne_zero (hp2 : p ≠ 2) : gammaL (p := p) ≠ 0 := by
  intro h; have := gammaL_sq (p := p); rw [h, zero_pow two_ne_zero] at this
  exact quadGaussSum_ne_zero hp2 this.symm

lemma galois_quadGaussSum_of_eps {σ : G} (h : epsG σ = 1) : σ (quadGaussSum (p := p)) =
    quadGaussSum := by
  rw [galois_quadGaussSum, h]; simp

lemma galois_quadGaussSum_of_eps_neg {σ : G} (h : epsG σ = -1) : σ (quadGaussSum (p := p)) =
    -quadGaussSum := by
  rw [galois_quadGaussSum, h]; simp

lemma galois_gammaL_of_eps {σ : G} (h : epsG σ = 1) :
    σ gammaL = gammaL (p := p) ∨ σ gammaL = -gammaL (p := p) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, gammaL_sq, galois_quadGaussSum_of_eps h]

lemma galois_gammaL_of_eps_neg {σ : G} (h : epsG σ = -1) :
    σ gammaL = sqrtNegOne * gammaL (p := p) ∨ σ gammaL = -(sqrtNegOne * gammaL (p := p)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, gammaL_sq, galois_quadGaussSum_of_eps_neg h, mul_pow, sqrtNegOne_sq, gammaL_sq];
      ring


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
