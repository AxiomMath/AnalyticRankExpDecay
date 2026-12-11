module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Lemma

/-!
# Elementary estimates for the second moment: dyadic sums and Gauss sums

Elementary facts used by the length-independent norm of Li's second moment.

The entireness of `L(s, sym² g)` is read off the Ramanujan–Petersson hypothesis. The dyadic
geometric sum `∑_{U = 2^j} w(U/K) [1 + U log(2 + U/E) / (K log(2 + K/E))]` is bounded by an
absolute constant: the terms with `U ≤ K` are at most `2 (U/K)^{1/4}`, and those with `U > K` at
most `3 (K/U)^2`, so both ranges are dominated by geometric series. Finally, the unnormalized
quadratic Gauss sums `τ_k(m)` are multiplicative up to the cross factor `(n/m)(m/n)` (via
Mathlib's `gaussSum` of the Jacobi character and the Chinese remainder theorem), and quadratic
reciprocity shows that the normalizer `ε_m` absorbs exactly this factor, so the normalized Gauss
sums are multiplicative in coprime odd moduli.

## Main results

* `isSymmetricSquareContinuation_symmetricSquareL`: `symmetricSquareL g` is the entire continuation
  of its Euler product.
* `exists_tsum_dualLengthEnvelope_dyadic_le`: the dyadic geometric sum is bounded independently of
  `K` and `E`.
* `quadraticCharacter_natCast_mul_left_of_ne_zero`: `χ_{ab}(n) = χ_a(n) χ_b(n)` for `n ≠ 0`.
* `quadraticGaussTau_mul`: `τ_k(mn) = (n/m)(m/n) τ_k(m) τ_k(n)` for coprime odd `m, n`.
* `gaussNormalizer_reciprocity`: `ε_{mn} (n/m)(m/n) = ε_m ε_n`.
* `quadraticGauss_mul_of_coprime`: the normalized Gauss sums are multiplicative in coprime odd
  moduli.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- **`L(·, sym² g)` is entire.** The function `symmetricSquareL g`, which selects a continuation
of the symmetric-square Euler product when one exists, is entire and agrees with the Euler
product for `Re s > 1`. -/
theorem isSymmetricSquareContinuation_symmetricSquareL (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) :
    IsSymmetricSquareContinuation g (symmetricSquareL g) := by
  have h : ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf formParameterSystem g f :=
    hRP.exists_isSymmetricSquareContinuation g
  unfold symmetricSquareL symmetricSquareLOf
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The normalized dual-length summand of the dyadic geometric sum. -/
private noncomputable def dualLengthSummand (t x : ℝ) : ℝ :=
  dualLengthEnvelope x * (1 + x * Real.log (2 + x * t) / Real.log (2 + t))

private theorem dualLengthSummand_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 ≤ dualLengthSummand t x := by
  have h1 : 0 ≤ Real.log (2 + x * t) := Real.log_nonneg (by nlinarith)
  have h2 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hw : 0 ≤ dualLengthEnvelope x := by
    unfold dualLengthEnvelope
    split_ifs with h1 h2
    · exact Real.rpow_nonneg h1.1.le (1 / 4 : ℝ)
    · exact Real.rpow_nonneg (by linarith) (-(4 : ℝ))
    · norm_num
  unfold dualLengthSummand
  positivity

private theorem dualLengthSummand_small {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hx1 : x ≤ 1) :
    dualLengthSummand t x ≤ 2 * x ^ (1 / 4 : ℝ) := by
  have hL : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  have hl : Real.log (2 + x * t) ≤ Real.log (2 + t) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog : 0 ≤ Real.log (2 + x * t) := Real.log_nonneg (by nlinarith)
  have hr : x * Real.log (2 + x * t) / Real.log (2 + t) ≤ 1 := by
    apply (div_le_one hL).mpr
    exact (mul_le_mul_of_nonneg_right hx1 hlog).trans (by simpa using hl)
  unfold dualLengthSummand dualLengthEnvelope
  rw [ite_eq_left ⟨hx, hx1⟩]
  nlinarith [Real.rpow_nonneg hx.le (1 / 4 : ℝ)]

private theorem dualLengthSummand_large {t x : ℝ} (ht : 0 < t) (hx : 1 ≤ x) :
    dualLengthSummand t x ≤ 3 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hL : 1 / 2 < Real.log (2 + t) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 + t)
    linarith [Real.log_two_gt_d9]
  have hl : Real.log (2 + x * t) ≤ Real.log x + Real.log (2 + t) := by
    rw [← Real.log_mul hx0.ne' (by positivity : (2 + t) ≠ 0)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlx := Real.log_le_sub_one_of_pos hx0
  have hl' : Real.log (2 + x * t) ≤ 2 * x * Real.log (2 + t) := by
    have := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2 * Real.log (2 + t) - 1 by linarith)
    nlinarith
  have hr : x * Real.log (2 + x * t) / Real.log (2 + t) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (2 + t))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl' hx0.le]
  have hw : dualLengthEnvelope x = 1 / x ^ 4 := by
    unfold dualLengthEnvelope
    split_ifs with h1 h2
    · have hxeq : x = 1 := le_antisymm h1.2 hx
      simp [hxeq]
    · simp [Real.rpow_neg hx0.le (4 : ℝ)]
    · exfalso
      exact h1 ⟨hx0, le_of_not_gt h2⟩
  rw [dualLengthSummand, hw]
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have he : (1 / x ^ 4) * (3 * x ^ 2) = 3 / x ^ 2 := by field_simp
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

private theorem dualLengthSummand_normalize {K E U : ℝ} (hK : 0 < K) (hE : 0 < E) :
    dualLengthSummand (K / E) (U / K) =
      dualLengthEnvelope (U / K) *
        (1 + U * Real.log (2 + U / E) / (K * Real.log (2 + K / E))) := by
  have he : U / K * (K / E) = U / E := by field_simp
  unfold dualLengthSummand
  rw [he]
  congr 2
  ring

/-- Reversing the dyadic indices exposes a geometric majorant below the transition. -/
private theorem dualLength_low_sum {t K : ℝ} (ht : 0 < t) (hK : 0 < K)
    (N : ℕ) (hNK : (2 : ℝ) ^ (N - 1) ≤ K) :
    ∑ j ∈ Finset.range N, dualLengthSummand t ((2 : ℝ) ^ j / K) ≤
      2 * (1 - ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹)⁻¹ := by
  let q : ℝ := ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    apply (inv_lt_one₀ (by positivity)).mpr
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hs := hasSum_geometric_of_lt_one hq0 hq1
  rw [← Finset.sum_range_reflect (fun j => dualLengthSummand t ((2 : ℝ) ^ j / K)) N]
  calc
    _ ≤ ∑ j ∈ Finset.range N, 2 * q ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hp : (2 : ℝ) ^ (N - 1 - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ (N - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hx : (2 : ℝ) ^ (N - 1 - j) / K ≤ ((2 : ℝ) ^ j)⁻¹ := by
        apply (div_le_iff₀ hK).mpr
        apply (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
        nlinarith [hNK]
      have hi : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact one_le_pow₀ (by norm_num)
      have he : (((2 : ℝ) ^ j)⁻¹) ^ (1 / 4 : ℝ) = q ^ j := by
        rw [Real.inv_rpow (by positivity)]
        have hh : ((2 : ℝ) ^ j) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ j := by
          rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
              Real.rpow_mul_natCast (by norm_num)]
        rw [hh, ← inv_pow]
      apply (dualLengthSummand_small ht (by positivity) (hx.trans hi)).trans
      rw [← he]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by norm_num)
    _ = 2 * ∑ j ∈ Finset.range N, q ^ j := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 - q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)

/-- A geometric majorant above the dyadic transition. -/
private theorem dualLength_high_term {t K : ℝ} (ht : 0 < t) (hK : 0 < K)
    (N j : ℕ) (hNK : K ≤ (2 : ℝ) ^ N) :
    dualLengthSummand t ((2 : ℝ) ^ (j + N) / K) ≤ 3 * (1 / 4 : ℝ) ^ j := by
  have hx : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + N) / K := by
    apply (le_div_iff₀ hK).mpr
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hNK (by positivity)
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  apply (dualLengthSummand_large ht (hj.trans hx)).trans
  calc
    _ ≤ 3 / ((2 : ℝ) ^ j) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    _ = 3 * (1 / 4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num

/-- The normalized dyadic series is summable. -/
private theorem dualLength_dyadic_summable {t K : ℝ} (ht : 0 < t) (hK : 0 < K) :
    Summable (fun j : ℕ => dualLengthSummand t ((2 : ℝ) ^ j / K)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 3
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun j => dualLengthSummand_nonneg ht (by positivity))
    (fun j => dualLength_high_term ht hK N j hN.le) hgeom.summable

/-- The normalized two dual geometric sums have an absolute uniform bound. -/
private theorem dualLength_dyadic_bound {t K : ℝ} (ht : 0 < t) (hK : 0 < K) :
    (∑' j : ℕ, dualLengthSummand t ((2 : ℝ) ^ j / K)) ≤
      2 * (1 - ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹)⁻¹ + 4 := by
  have hex : ∃ N : ℕ, K ≤ (2 : ℝ) ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
    exact ⟨N, hN.le⟩
  let N := Nat.find hex
  have hNK : K ≤ (2 : ℝ) ^ N := Nat.find_spec hex
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 3
  have htail : Summable (fun j : ℕ => dualLengthSummand t ((2 : ℝ) ^ (j + N) / K)) :=
    Summable.of_nonneg_of_le (fun j => dualLengthSummand_nonneg ht (by positivity))
      (fun j => dualLength_high_term ht hK N j hNK) hgeom.summable
  have hs := dualLength_dyadic_summable ht hK
  rw [← hs.sum_add_tsum_nat_add N]
  have htbound : (∑' j : ℕ, dualLengthSummand t ((2 : ℝ) ^ (j + N) / K)) ≤ 4 := by
    calc
      _ ≤ ∑' j : ℕ, 3 * (1 / 4 : ℝ) ^ j := htail.tsum_le_tsum
        (fun j => dualLength_high_term ht hK N j hNK) hgeom.summable
      _ = 4 := by rw [hgeom.tsum_eq]; norm_num
  have hlbound : (∑ j ∈ Finset.range N, dualLengthSummand t ((2 : ℝ) ^ j / K)) ≤
      2 * (1 - ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹)⁻¹ := by
    by_cases hN : N = 0
    · rw [hN]; simp only [Finset.range_zero, Finset.sum_empty]
      have hq : ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ < 1 :=
        (inv_lt_one₀ (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
      positivity
    · apply dualLength_low_sum ht hK N
      exact (lt_of_not_ge (Nat.find_min hex (show N - 1 < N by omega))).le
  exact add_le_add hlbound htbound

/-- **Dyadic geometric sum.** For `K, E > 0`,
`∑_{U = 2^j, j ≥ 0} w(U/K) [1 + U log(2 + U/E) / (K log(2 + K/E))] ≪ 1`, with an absolute
implied constant: the series converges and its sum is bounded by a constant independent of
`K` and `E`. Here `w = dualLengthEnvelope`. -/
theorem exists_tsum_dualLengthEnvelope_dyadic_le :
    ∃ C : ℝ, ∀ K E : ℝ, 0 < K → 0 < E →
      Summable (fun j : ℕ =>
        dualLengthEnvelope ((2 : ℝ) ^ j / K) *
          (1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E) / (K * Real.log (2 + K / E)))) ∧
      ∑' j : ℕ,
        dualLengthEnvelope ((2 : ℝ) ^ j / K) *
          (1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E) / (K * Real.log (2 + K / E))) ≤ C := by
  refine ⟨2 * (1 - ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹)⁻¹ + 4, ?_⟩
  intro K E hK hE
  constructor
  · simpa only [dualLengthSummand_normalize hK hE] using
      dualLength_dyadic_summable (div_pos hK hE) hK
  · simpa only [dualLengthSummand_normalize hK hE] using
      dualLength_dyadic_bound (div_pos hK hE) hK

/-! ### Quadratic character via the Jacobi symbol -/

/-- Numerator multiplicativity of `quadraticCharacter` at positive arguments. -/
lemma quadraticCharacter_natCast_mul_left_of_ne_zero (a b : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadraticCharacter (a * b) (n : ℤ) =
      quadraticCharacter a (n : ℤ) * quadraticCharacter b (n : ℤ) := by
  classical
  rw [quadraticCharacter_natCast_of_ne_zero (a * b) hn, quadraticCharacter_natCast_of_ne_zero a hn,
    quadraticCharacter_natCast_of_ne_zero b hn]
  change n.factorization.support.prod (fun p => kroneckerLocal (a * b) p ^ n.factorization p) =
    n.factorization.support.prod (fun p => kroneckerLocal a p ^ n.factorization p) *
      n.factorization.support.prod (fun p => kroneckerLocal b p ^ n.factorization p)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [kroneckerLocal_mul a b (Nat.prime_of_mem_primeFactors hp), mul_pow]

/-- The character of `-1` at an odd modulus. -/
private lemma quadraticCharacter_neg_one_of_odd {m : ℕ} (hm : Odd m) :
    quadraticCharacter (-1) (m : ℤ) = if m % 4 = 1 then 1 else -1 := by
  classical
  rw [quadraticCharacter_natCast_eq_jacobiSym (-1) hm, jacobiSym.at_neg_one hm]
  by_cases h : m % 4 = 1
  · rw [ite_eq_left h]
    rw [ZMod.χ₄_nat_one_mod_four h]
    norm_num
  · rw [ite_eq_right h]
    have h3 : m % 4 = 3 := (Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm)).resolve_left h
    rw [ZMod.χ₄_nat_three_mod_four h3]
    norm_num

/-- The Jacobi character on the residue ring, as a `MulChar`. -/
private noncomputable def jacobiMulChar (n : ℕ) (hn : Odd n) : MulChar (ZMod n) ℂ where
  toFun := fun x => (jacobiSym (x.val : ℤ) n : ℂ)
  map_one' := by
    let : NeZero n := ⟨hn.pos.ne'⟩
    by_cases h : n = 1
    · subst n; simp
    · rw [ZMod.val_one'' h, Nat.cast_one, jacobiSym.one_left, Int.cast_one]
  map_mul' := by
    let : NeZero n := ⟨hn.pos.ne'⟩
    intro x y
    rw [ZMod.val_mul, Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left,
      jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' := by
    let : NeZero n := ⟨hn.pos.ne'⟩
    intro x hx
    apply Int.cast_eq_zero.mpr
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hc
    apply hx
    have hv : x.val.Coprime n := by
      change Nat.gcd x.val n = 1 at hc
      exact hc
    have hu : IsUnit (x.val : ZMod n) := (ZMod.isUnit_iff_coprime x.val n).mpr hv
    simpa [ZMod.natCast_zmod_val x] using hu

private lemma jacobiMulChar_apply_int (n : ℕ) (hn : Odd n) (a : ℤ) :
    jacobiMulChar n hn (a : ZMod n) = quadraticCharacter a (n : ℤ) := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  change (jacobiSym (((a : ZMod n).val : ℕ) : ℤ) n : ℂ) = quadraticCharacter a (n : ℤ)
  rw [quadraticCharacter_natCast_eq_jacobiSym a hn]
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_intCast, Int.emod_emod]

/-- The unnormalized Gauss sum as Mathlib's `gaussSum`. -/
private lemma quadraticGaussTau_eq_gaussSum (k : ℤ) (m : ℕ) [NeZero m] (hm : Odd m) :
    quadraticGaussTau k m =
      gaussSum (jacobiMulChar m hm) (ZMod.stdAddChar.mulShift (k : ZMod m)) := by
  rw [gaussSum, ← (ZMod.finEquiv m).toEquiv.sum_comp]
  rw [quadraticGaussTau, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  have he : ZMod.finEquiv m b = (b.val : ZMod m) := by
    rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv m) b)]
    congr 1
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  change (ZMod.finEquiv m).toEquiv b = (b.val : ZMod m) at he
  rw [he]
  have hχ := jacobiMulChar_apply_int m hm (b.val : ℤ)
  simp only [Int.cast_natCast] at hχ
  rw [hχ, AddChar.mulShift_apply]
  have hexp : ZMod.stdAddChar ((k : ZMod m) * (b.val : ZMod m)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) * (k : ℂ) / (m : ℂ)) := by
    rw [← Int.cast_natCast b.val, ← Int.cast_mul, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [hexp]

/-- The map `(b₁, b₂) ↦ n b₁ + m b₂` from `ZMod m × ZMod n` to `ZMod (m n)` is bijective for
coprime `m, n`. -/
private lemma weightedCRT_bijective (m n : ℕ) [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (fun b : ZMod m × ZMod n =>
      ((n * b.1.val + m * b.2.val : ℕ) : ZMod (m * n))) := by
  let e := ZMod.chineseRemainder hc
  have he (b : ZMod m × ZMod n) :
      e ((n * b.1.val + m * b.2.val : ℕ) : ZMod (m * n)) =
        ((n : ZMod m) * b.1, (m : ZMod n) * b.2) := by
    dsimp only [e]
    rw [map_natCast]
    apply Prod.ext <;> simp
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hc.symm
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime m n).mpr hc
  constructor
  · intro x y hxy
    have heq := congrArg e hxy
    rw [he, he, ← hu, ← hv] at heq
    exact Prod.ext (u.mulLeft_bijective.injective (congrArg Prod.fst heq))
      (v.mulLeft_bijective.injective (congrArg Prod.snd heq))
  · intro z
    obtain ⟨x, hx⟩ := u.mulLeft_bijective.surjective (e z).1
    obtain ⟨y, hy⟩ := v.mulLeft_bijective.surjective (e z).2
    refine ⟨(x, y), e.injective ?_⟩
    rw [he, ← hu, ← hv]
    exact Prod.ext hx hy

/-- Unnormalized Gauss sums have the quadratic reciprocity cross factor. -/
lemma quadraticGaussTau_mul (k : ℤ) (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (hc : m.Coprime n) :
    quadraticGaussTau k (m * n) =
      quadraticCharacter n (m : ℤ) * quadraticCharacter m (n : ℤ) *
        (quadraticGaussTau k m * quadraticGaussTau k n) := by
  let : NeZero m := ⟨hm.pos.ne'⟩
  let : NeZero n := ⟨hn.pos.ne'⟩
  let : NeZero (m * n) := ⟨mul_ne_zero hm.pos.ne' hn.pos.ne'⟩
  have hM : Odd (m * n) := hm.mul hn
  rw [quadraticGaussTau_eq_gaussSum _ _ hM, quadraticGaussTau_eq_gaussSum _ _ hm,
    quadraticGaussTau_eq_gaussSum _ _ hn]
  simp only [gaussSum]
  rw [← (weightedCRT_bijective m n hc).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  have hχ : jacobiMulChar (m * n) hM ((n * b.val + m * d.val : ℕ) : ZMod (m * n)) =
      quadraticCharacter n (m : ℤ) * quadraticCharacter m (n : ℤ) *
        (jacobiMulChar m hm b * jacobiMulChar n hn d) := by
    have hc1 := jacobiMulChar_apply_int (m * n) hM ((n * b.val + m * d.val : ℕ) : ℤ)
    have hc2 := jacobiMulChar_apply_int m hm (b.val : ℤ)
    have hc3 := jacobiMulChar_apply_int n hn (d.val : ℤ)
    rw [← Int.cast_natCast (n * b.val + m * d.val)]
    rw [hc1]
    rw [show jacobiMulChar m hm b = quadraticCharacter (b.val : ℤ) (m : ℤ) by
      simpa [ZMod.natCast_zmod_val] using hc2]
    rw [show jacobiMulChar n hn d = quadraticCharacter (d.val : ℤ) (n : ℤ) by
      simpa [ZMod.natCast_zmod_val] using hc3]
    have ht : quadraticCharacter ((n * b.val + m * d.val : ℕ) : ℤ) ((m * n : ℕ) : ℤ) =
        quadraticCharacter ((n * b.val + m * d.val : ℕ) : ℤ) (m : ℤ) *
          quadraticCharacter ((n * b.val + m * d.val : ℕ) : ℤ) (n : ℤ) := by
      exact quadraticCharacter_natCast_mul ((n * b.val + m * d.val : ℕ) : ℤ)
        hm.pos.ne' hn.pos.ne'
    rw [ht]
    have h1 : quadraticCharacter ((n * b.val + m * d.val : ℕ) : ℤ) (m : ℤ) =
        quadraticCharacter n (m : ℤ) * quadraticCharacter (b.val : ℤ) (m : ℤ) := by
      have hmod : Int.ModEq m ((n * b.val + m * d.val : ℕ) : ℤ) (n * (b.val : ℤ)) := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(d.val : ℤ), ?_⟩
        push_cast
        ring
      rw [quadraticCharacter_natCast_modEq hm hmod]
      have hmul := quadraticCharacter_natCast_mul_left_of_ne_zero n (b.val : ℤ)
          (hm.pos.ne' : (m : ℕ) ≠ 0)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have h2 : quadraticCharacter ((n * b.val + m * d.val : ℕ) : ℤ) (n : ℤ) =
        quadraticCharacter m (n : ℤ) * quadraticCharacter (d.val : ℤ) (n : ℤ) := by
      have hmod : Int.ModEq n ((n * b.val + m * d.val : ℕ) : ℤ) (m * (d.val : ℤ)) := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(b.val : ℤ), ?_⟩
        push_cast
        ring
      rw [quadraticCharacter_natCast_modEq hn hmod]
      have hmul := quadraticCharacter_natCast_mul_left_of_ne_zero m (d.val : ℤ)
          (hn.pos.ne' : (n : ℕ) ≠ 0)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    rw [h1, h2]
    ring
  have hψ : ZMod.stdAddChar.mulShift (k : ZMod (m * n))
      ((n * b.val + m * d.val : ℕ) : ZMod (m * n)) =
      ZMod.stdAddChar.mulShift (k : ZMod m) b *
        ZMod.stdAddChar.mulShift (k : ZMod n) d := by
    simp only [AddChar.mulShift_apply]
    have hb' : (k : ZMod m) * b = ((k * (b.val : ℤ) : ℤ) : ZMod m) := by simp
    have hd' : (k : ZMod n) * d = ((k * (d.val : ℤ) : ℤ) : ZMod n) := by simp
    have hbd : (k : ZMod (m * n)) * ((n * b.val + m * d.val : ℕ) : ZMod (m * n)) =
        ((k * ((n : ℤ) * b.val + m * d.val) : ℤ) : ZMod (m * n)) := by simp
    rw [hb', hd', hbd, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    push_cast
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.pos.ne'
    field_simp
  rw [hχ, hψ]
  ring

/-- The normalizer is `1` or `-I` according to the odd modulus modulo four. -/
private lemma gaussNormalizer_mod_four {m : ℕ} (hm : Odd m) :
    gaussNormalizer m = if m % 4 = 1 then 1 else -Complex.I := by
  rw [gaussNormalizer, quadraticCharacter_neg_one_of_odd hm]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with h | h
  · rw [ite_eq_left h]
    rw [ite_eq_left h]
    ring
  · rw [ite_eq_right (by omega)]
    rw [ite_eq_right (by omega)]
    ring

/-- Quadratic reciprocity exactly cancels the CRT cross factor in the normalizer. -/
lemma gaussNormalizer_reciprocity (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (hc : m.Coprime n) :
    gaussNormalizer (m * n) * (quadraticCharacter n (m : ℤ) * quadraticCharacter m (n : ℤ)) =
      gaussNormalizer m * gaussNormalizer n := by
  have hs : quadraticCharacter m (n : ℤ) ^ 2 = 1 := by
    rw [quadraticCharacter_natCast_eq_jacobiSym _ hn, ← Int.cast_pow]
    rw [jacobiSym.sq_one]
    · norm_num
    · change Nat.gcd m n = 1
      exact hc
  have hr := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm) (Nat.odd_iff.mp hn)
  have hχ : quadraticCharacter n (m : ℤ) =
      if n % 4 = 3 ∧ m % 4 = 3 then -quadraticCharacter m (n : ℤ) else quadraticCharacter m
          (n : ℤ) := by
    rw [quadraticCharacter_natCast_eq_jacobiSym _ hm, quadraticCharacter_natCast_eq_jacobiSym _ hn]
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hn) (Nat.odd_iff.mp hm)]
    simp
  rw [hχ, gaussNormalizer_mod_four (hm.mul hn), gaussNormalizer_mod_four hm,
    gaussNormalizer_mod_four hn, Nat.mul_mod]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with hm4 | hm4 <;>
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with hn4 | hn4 <;>
    simp [hm4, hn4, ← sq, hs, Complex.I_sq]

/-- Normalized quadratic Gauss sums are multiplicative in coprime odd moduli. -/
theorem quadraticGauss_mul_of_coprime (k : ℤ) (m₁ m₂ : ℕ) (h₁ : Odd m₁) (h₂ : Odd m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    quadraticGauss k (m₁ * m₂) = quadraticGauss k m₁ * quadraticGauss k m₂ := by
  rw [quadraticGauss, quadraticGaussTau_mul k m₁ m₂ h₁ h₂ hcop]
  rw [← mul_assoc, gaussNormalizer_reciprocity m₁ m₂ h₁ h₂ hcop]
  simp only [quadraticGauss]
  ring

end AnalyticRankExpDecay
