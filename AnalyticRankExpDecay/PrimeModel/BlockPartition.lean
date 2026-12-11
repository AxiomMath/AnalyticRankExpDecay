module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

import AnalyticRankExpDecay.NumberTheory.Squarefree.ProgressionCount
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.CategoryTheory.Category.Init

/-!
# The prime-block partition and the weighted correction moments

The block endpoints `z_s = D^{ε₀ w_i / k_s²}` strictly increase along the retained list, since the
block degrees strictly decrease. Hence the prime blocks `(z_{s-1}, z_s]` partition `(y, Z_i]` and
the block polynomials `P_s` add up, at every multiplicative state, to the prime sum
`∑_{y < p ≤ Z_i, p ∉ S} λ_f(p) ξ_p p^{-σ}`.

The second part bounds the exponential moments of the correction polynomial
`W = ∑_p (β₂(p) (ξ_p² - 1) + β₃(p) ξ_p³)`: on the states `ξ_p ∈ {-1, 0, 1}` it equals
`∑_p (β₃(p) ξ_p - β₂(p) 1_{ξ_p = 0})`, whose exponential moment factors into local moments
`(1 - ν) cosh T + ν e^u ≤ exp (T²/2 + ν (e^u - 1))`, and `∑_{p > y} p⁻² ≤ 2 / y` gives
`E_ν (e^{v |W|} |W|^a) ≤ C_{v,a} y^{-a}`.

## Main results

* `block_endpoints_strict`: `z_s < z_t` for `s < t < R_i`.
* `blockPolynomial_sum_eq_prime_sum`: the exact prime-block partition.
* `correctionPolynomial_exp_moment`: `E_ν (e^{v |W|} |W|^a) ≤ C_{v,a} y^{-a}`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-- **Strictly increasing block endpoints.** For admissible band data and integers
`0 ≤ s < t < R_i`, `z_s < z_t`. -/
theorem block_endpoints_strict (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) (s t : ℕ)
    (hst : s < t) (ht : t < retainedCount D j i) :
    blockEndpoint D J i s < blockEndpoint D J i t := by
  have hd := blockDegree_strictAnti_retained hst ht
  have hp : (0 : ℝ) < blockDegree D t := by exact_mod_cast blockDegree_pos_of_retained ht
  have hd' : (blockDegree D t : ℝ) < blockDegree D s := by exact_mod_cast hd
  apply Real.rpow_lt_rpow_of_exponent_lt h.one_lt
  apply div_lt_div_of_pos_left (mul_pos primeBudget_pos h.bandLower_pos) (sq_pos_of_pos hp)
  nlinarith

private theorem blockEndpoint_mono (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i)
    {s t : ℕ} (hst : s ≤ t) (ht : t < retainedCount D j i) :
    blockEndpoint D J i s ≤ blockEndpoint D J i t := by
  rcases hst.lt_or_eq with hlt | heq
  · exact (block_endpoints_strict D J j i h s t hlt ht).le
  · rw [heq]

open Classical in
/-- Exact prime-block partition. For admissible band data with `R_i ≥ 1` and `5 ≤ y ≤ Z_i`, and
for every state `ξ`, the block polynomials `P_s`, `0 ≤ s < R_i`, evaluated at `ξ` (through the
multiplicative state), add up to
`∑_{y < p ≤ Z_i, p ∉ S} λ_f(p) ξ_p p^{-σ}`, where `σ = 1/2 + j / log D`, `y` is the small-prime
cutoff and `Z_i` the final endpoint. -/
theorem blockPolynomial_sum_eq_prime_sum (f : HolomorphicNewform) (S : Finset ℕ)
    (D : ℝ) (J j i : ℕ) (hband : ModelBandData D J j i) (hR : 1 ≤ retainedCount D j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) (hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i)
    (xi : ℕ → ℂ) :
    ∑ s ∈ Finset.range (retainedCount D j i),
        finitePolynomialEval
          (blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
            (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState xi) =
      ∑ p ∈ (Finset.range (Nat.floor (finalEndpoint D J j i) + 1)).filter
          (fun p => p.Prime ∧ p ∉ S ∧ smallPrimeCutoff D J i < (p : ℝ) ∧
            (p : ℝ) ≤ finalEndpoint D J j i),
        ((normalizedHeckeCoeff f p : ℝ) : ℂ) * xi p * (((p : ℝ) ^ (-(modelSigma D j)) : ℝ) : ℂ) :=
          by
  set R := retainedCount D j i with hRdef
  set y := smallPrimeCutoff D J i
  set σ := modelSigma D j
  set Z := finalEndpoint D J j i with hZdef
  let z : ℕ → ℝ := fun s => blockEndpoint D J i s
  let lo : ℕ → ℝ := fun s => blockLowerEndpoint D J i s
  let g : ℕ → ℂ := fun p =>
    ((normalizedHeckeCoeff f p : ℝ) : ℂ) * xi p * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)
  let Fs : ℕ → Finset ℕ := fun s => (Finset.range (Nat.floor (z s) + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ lo s < (p : ℝ) ∧ (p : ℝ) ≤ z s)
  have hZ : Z = z (R - 1) := rfl
  have hzZ : ∀ s < R, z s ≤ Z := fun s hs => by
    rw [hZ]; exact blockEndpoint_mono D J j i hband (by omega) (by omega)
  -- each block evaluates to its prime sum
  have hblock : ∀ s, finitePolynomialEval
      (blockPolynomial f S σ y (lo s) (z s)) (multiplicativeState xi) = ∑ p ∈ Fs s, g p := by
    intro s
    rw [blockPolynomial, finitePolynomialEval_finsetSum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.1 hp).2.1
    rw [finitePolynomialEval_single, multiplicativeState_apply_prime xi hpp]
    simp only [g]
    ring
  refine (Finset.sum_congr rfl fun s _ => hblock s).trans ?_
  -- pairwise disjoint
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range R)) Fs := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    rw [Function.onFun, Finset.disjoint_left]
    intro p hps hpt
    obtain ⟨-, -, -, hps1, hps2⟩ := (Finset.mem_filter.1 hps).2
    obtain ⟨-, -, -, hpt1, hpt2⟩ := (Finset.mem_filter.1 hpt).2
    rcases Nat.lt_or_gt_of_ne hst with h | h
    · -- s < t : p ≤ z s ≤ z (t-1) < p
      have ht0 : t ≠ 0 := by omega
      have hlo : lo t = z (t - 1) := by simp [lo, z, blockLowerEndpoint, ht0]
      have := blockEndpoint_mono D J j i hband (show s ≤ t - 1 by omega) (by omega)
      rw [hlo] at hpt1
      change z s ≤ z (t - 1) at this
      linarith
    · have hs0 : s ≠ 0 := by omega
      have hlo : lo s = z (s - 1) := by simp [lo, z, blockLowerEndpoint, hs0]
      have := blockEndpoint_mono D J j i hband (show t ≤ s - 1 by omega) (by omega)
      rw [hlo] at hps1
      change z t ≤ z (s - 1) at this
      linarith
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Fs]
  constructor
  · rintro ⟨s, hs, -, hp, hpS, hyp, -, hpz⟩
    have hpZ : (p : ℝ) ≤ Z := hpz.trans (hzZ s hs)
    have hZ0 : 0 ≤ Z := le_trans (by linarith) hyZ
    refine ⟨?_, hp, hpS, hyp, hpZ⟩
    have := Nat.le_floor hpZ
    omega
  · rintro ⟨-, hp, hpS, hyp, hpZ⟩
    have hex : ∃ s, s < R ∧ (p : ℝ) ≤ z s := ⟨R - 1, by omega, hZ ▸ hpZ⟩
    let s := Nat.find hex
    have hs : s < R ∧ (p : ℝ) ≤ z s := Nat.find_spec hex
    have hmin : ∀ t < s, ¬ (t < R ∧ (p : ℝ) ≤ z t) := fun t ht => Nat.find_min hex ht
    refine ⟨s, hs.1, ?_, hp, hpS, hyp, ?_, hs.2⟩
    · have hz0 : 0 ≤ z s := le_trans (Nat.cast_nonneg p) hs.2
      have := Nat.le_floor hs.2
      omega
    · by_cases hs0 : s = 0
      · have hlo : lo s = 1 := by simp [lo, blockLowerEndpoint, hs0]
        rw [hlo]
        exact_mod_cast hp.one_lt
      · have hlo : lo s = z (s - 1) := by simp [lo, z, blockLowerEndpoint, hs0]
        rw [hlo]
        have := hmin (s - 1) (by omega)
        push Not at this
        exact this (by omega)

/-! ### Weighted correction moments -/

/-- `∑_{p ∈ P} p⁻² ≤ 2 / y` for a finite set of integers `p > y ≥ 2`. -/
private theorem sum_inv_sq_le_of_lt {y : ℝ} (hy : 2 ≤ y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, y < p) :
    (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) ≤ 2 / y := by
  classical
  let H := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hH : 0 < H := by
    dsimp [H]
    exact Nat.floor_pos.mpr (by linarith)
  have hHp (p : ℕ) (hp : p ∈ P) : H + 1 ≤ p := by
    have := (Nat.floor_le hy0).trans_lt (hP p hp)
    have : H < p := by exact_mod_cast this
    omega
  let Q := P.image (fun p => p - (H + 1))
  have he : (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) =
      ∑ n ∈ Q, ((n + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.sub_add_cancel (hHp p hp)]
    · intro p hp q hq heq
      have := hHp p hp
      have := hHp q hq
      dsimp at heq
      omega
  have hs : Summable (fun n : ℕ => ((n + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2) := by
    apply (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹ ^ 2) (H + 1)).mpr
    simpa only [inv_pow] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  rw [he]
  calc
    _ ≤ ∑' n : ℕ, ((n + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2 :=
      Summable.sum_le_tsum Q (fun n _ => sq_nonneg _) hs
    _ ≤ (H : ℝ)⁻¹ := Squarefree.tsum_reciprocal_square_tail_le H hH
    _ ≤ 2 / y := by
      have hcast : (0 : ℝ) < H := by exact_mod_cast hH
      have hfloor : y < (H : ℝ) + 1 := Nat.lt_floor_add_one y
      rw [inv_eq_one_div, div_le_div_iff₀ hcast (by linarith : 0 < y)]
      nlinarith

private theorem exp_sub_one_le_mul_exp {u c : ℝ} (hu : 0 ≤ u) (huc : u ≤ c) :
    Real.exp u - 1 ≤ u * Real.exp c := by
  have h := Real.add_one_le_exp (-u)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [← Real.exp_add] at hh
  simp only [neg_add_cancel, Real.exp_zero] at hh
  have hc := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huc) hu
  nlinarith

private theorem rpow_le_factorial_mul_exp {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x ^ a ≤ (⌈a⌉₊.factorial : ℝ) * Real.exp x := by
  have hf : (1 : ℝ) ≤ (⌈a⌉₊.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos ⌈a⌉₊
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 ha).trans
      (one_le_mul_of_one_le_of_one_le hf (Real.one_le_exp_iff.mpr hx))
  · have hp : x ^ a ≤ x ^ ⌈a⌉₊ := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) (Nat.le_ceil a)
    have hh := Real.pow_div_factorial_le_exp x hx ⌈a⌉₊
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (⌈a⌉₊.factorial : ℝ))] at hh
    exact hp.trans (by simpa only [mul_comm] using hh)

/-- `e^{v z} z^a ≤ ⌈a⌉! y^{-a} e^{(1+v) y z}` for `y ≥ 1`, `z ≥ 0`. -/
private theorem exp_mul_mul_rpow_le {v a y z : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    Real.exp (v * z) * z ^ a ≤
      (⌈a⌉₊.factorial : ℝ) * y ^ (-a) * Real.exp ((1 + v) * y * z) := by
  have hy0 : 0 < y := by linarith
  have hpow : z ^ a = y ^ (-a) * (y * z) ^ a := by
    rw [Real.mul_rpow hy0.le hz, Real.rpow_neg hy0.le]
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hy0 a)), one_mul]
  rw [hpow]
  have hm := rpow_le_factorial_mul_exp ha (mul_nonneg hy0.le hz)
  calc
    _ ≤ Real.exp (v * z) * (y ^ (-a) * ((⌈a⌉₊.factorial : ℝ) * Real.exp (y * z))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hy0.le _)) (Real.exp_pos _).le
    _ = (⌈a⌉₊.factorial : ℝ) * y ^ (-a) * Real.exp (v * z + y * z) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg hv hz) (sub_nonneg.mpr hy)]

private theorem primeStateLaw_nonneg (nu : ℕ → ℝ) (p : ℕ)
    (h0 : 0 ≤ nu p) (h1 : nu p ≤ 1) (i : Fin 3) :
    0 ≤ primeStateLaw nu p i := by
  fin_cases i <;> simp [primeStateLaw] <;> linarith

private theorem zeroMass_le_inv {ν : ℕ → ℝ}
    (hν : ν = integerZeroMass ∨ ν = squarefreeZeroMass)
    {p : ℕ} (hp : p.Prime) : ν p ≤ (p : ℝ)⁻¹ := by
  rcases hν with rfl | rfl
  · rfl
  · unfold squarefreeZeroMass
    apply (inv_le_inv₀ (by linarith) (by exact_mod_cast hp.pos)).mpr
    linarith

/-- The local exponential moment of one prime coordinate: for the law
`μ = ((1-ν)/2, ν, (1-ν)/2)` on `{-1, 0, 1}`,
`E e^{T ξ + u 1_{ξ = 0}} = (1-ν) cosh T + ν e^u ≤ exp(T²/2 + ν(e^u - 1))`. -/
private theorem sum_primeStateLaw_mul_exp_le (ν : ℕ → ℝ) (p : ℕ) (T u : ℝ) (hν0 : 0 ≤ ν p)
    (hu : 0 ≤ u) :
    ∑ i : Fin 3, primeStateLaw ν p i *
        Real.exp (T * (((i : ℕ) : ℝ) - 1) + u * (if i = 1 then 1 else 0)) ≤
      Real.exp (T ^ 2 / 2 + ν p * (Real.exp u - 1)) := by
  have hsum : ∑ i : Fin 3, primeStateLaw ν p i *
        Real.exp (T * (((i : ℕ) : ℝ) - 1) + u * (if i = 1 then 1 else 0)) =
      (1 - ν p) * Real.cosh T + ν p * Real.exp u := by
    simp [Fin.sum_univ_succ, primeStateLaw, Real.cosh_eq]
    ring_nf
  rw [hsum]
  have hc1 := Real.one_le_cosh T
  have hcosh := Real.cosh_le_exp_half_sq T
  have heu : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hw : 0 ≤ ν p * (Real.exp u - 1) := mul_nonneg hν0 (by linarith)
  have hwexp := Real.add_one_le_exp (ν p * (Real.exp u - 1))
  rw [Real.exp_add]
  calc (1 - ν p) * Real.cosh T + ν p * Real.exp u ≤
        Real.cosh T * (1 + ν p * (Real.exp u - 1)) := by
        nlinarith [mul_nonneg (mul_nonneg hν0 (Real.exp_pos u).le) (sub_nonneg.2 hc1)]
    _ ≤ Real.exp (T ^ 2 / 2) * Real.exp (ν p * (Real.exp u - 1)) :=
        mul_le_mul hcosh (by linarith) (by linarith) (Real.exp_pos _).le

/-- The exponential moment of `ε U + X` (with `U = ∑ β₃(p) ξ_p`, `X = ∑ 1_{ξ_p = 0}/p`) at scale
`c y`, computed exactly as a product of local moments and then bounded. -/
private theorem sum_prod_primeStateLaw_mul_exp_le (ν : ℕ → ℝ) (Q : Finset ℕ) {y c ε : ℝ}
    (hy : 2 ≤ y) (hc : 0 ≤ c) (hε : ε ^ 2 = 1) (hQ : ∀ p ∈ Q, y < p) (hν0 : ∀ p ∈ Q, 0 ≤ ν p)
    (hν1 : ∀ p ∈ Q, ν p ≤ (p : ℝ)⁻¹) (β₃ : ℕ → ℝ)
    (hβ₃ : ∀ p ∈ Q, β₃ p ^ 2 ≤ (p : ℝ)⁻¹ ^ 3) :
    (∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) *
      Real.exp (c * y * (ε * ∑ p : ↥Q, β₃ p * (((s p : ℕ) : ℝ) - 1) +
        ∑ p : ↥Q, (p : ℝ)⁻¹ * (if s p = 1 then 1 else 0)))) ≤
      Real.exp (2 * (c ^ 2 / 2 + c * Real.exp c)) := by
  classical
  have hy0 : 0 < y := by linarith
  set κ := c ^ 2 / 2 + c * Real.exp c with hκ
  have hsplit : ∀ s : ↥Q → Fin 3,
      Real.exp (c * y * (ε * ∑ p : ↥Q, β₃ p * (((s p : ℕ) : ℝ) - 1) +
        ∑ p : ↥Q, (p : ℝ)⁻¹ * (if s p = 1 then 1 else 0))) =
      ∏ p : ↥Q, Real.exp ((c * y * ε * β₃ p) * (((s p : ℕ) : ℝ) - 1) +
        (c * y * (p : ℝ)⁻¹) * (if s p = 1 then 1 else 0)) := by
    intro s
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  simp_rw [hsplit, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : ↥Q) (i : Fin 3) => primeStateLaw ν p i *
    Real.exp ((c * y * ε * β₃ p) * (((i : ℕ) : ℝ) - 1) +
      (c * y * (p : ℝ)⁻¹) * (if i = 1 then 1 else 0)))]
  have hloc : ∀ p : ↥Q, ∑ i : Fin 3, primeStateLaw ν p i *
      Real.exp ((c * y * ε * β₃ p) * (((i : ℕ) : ℝ) - 1) +
        (c * y * (p : ℝ)⁻¹) * (if i = 1 then 1 else 0)) ≤
      Real.exp (κ * y * (p : ℝ)⁻¹ ^ 2) := by
    intro p
    have hp := hQ p p.2
    have hp0 : (0 : ℝ) < p := hy0.trans hp
    set q : ℝ := (p : ℝ)⁻¹ with hq
    have hq0 : 0 < q := inv_pos.mpr hp0
    have hyq : y * q ≤ 1 := by
      rw [hq, ← div_eq_mul_inv, div_le_one hp0]; exact hp.le
    have hu0 : 0 ≤ c * y * q := by positivity
    refine (sum_primeStateLaw_mul_exp_le ν p _ _ (hν0 p p.2) hu0).trans (Real.exp_le_exp.mpr ?_)
    have hT : (c * y * ε * β₃ p) ^ 2 ≤ c ^ 2 * y * q ^ 2 := by
      have h1 : (c * y * ε * β₃ p) ^ 2 = c ^ 2 * y ^ 2 * β₃ p ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hε]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left (hβ₃ p p.2) (by positivity : 0 ≤ c ^ 2 * y ^ 2)
      have h3 : c ^ 2 * y ^ 2 * q ^ 3 = c ^ 2 * y * q ^ 2 * (y * q) := by ring
      have h4 : c ^ 2 * y * q ^ 2 * (y * q) ≤ c ^ 2 * y * q ^ 2 :=
        mul_le_of_le_one_right (by positivity) hyq
      linarith
    have hE : Real.exp (c * y * q) - 1 ≤ c * y * q * Real.exp c :=
      exp_sub_one_le_mul_exp hu0 (by nlinarith)
    have hE0 : 0 ≤ Real.exp (c * y * q) - 1 := by
      linarith [Real.one_le_exp_iff.mpr hu0]
    have hN : ν p * (Real.exp (c * y * q) - 1) ≤ q * (c * y * q * Real.exp c) :=
      mul_le_mul (hν1 p p.2) hE hE0 hq0.le
    rw [hκ]
    nlinarith
  calc
    _ ≤ ∏ p : ↥Q, Real.exp (κ * y * (p : ℝ)⁻¹ ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact Finset.sum_nonneg fun i _ => mul_nonneg
          (primeStateLaw_nonneg ν p (hν0 p p.2)
            ((hν1 p p.2).trans (inv_le_one_of_one_le₀ (by linarith [hQ p p.2]))) i)
          (Real.exp_pos _).le
      · intro p _
        exact hloc p
    _ = Real.exp (κ * y * ∑ p ∈ Q, (p : ℝ)⁻¹ ^ 2) := by
      rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort Q]
    _ ≤ Real.exp (2 * κ) := by
      apply Real.exp_le_exp.mpr
      have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
      have hh := mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_lt hy Q hQ)
        (show 0 ≤ κ * y by positivity)
      have heq : κ * y * (2 / y) = 2 * κ := by field_simp
      linarith

/-- The finite form of the correction moment: for a state-dependent value
`E = ∑_{p} (β₃(p) ξ_p - β₂(p) 1_{ξ_p = 0})` with `|β₂(p)| ≤ 1/p` and `β₃(p)² ≤ p^{-3}`,
`E(e^{v|E|} |E|^a) ≤ K y^{-a}`, with `K` depending only on `v, a`. -/
private theorem exists_correction_moment_bound {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    ∃ K : ℝ, ∀ (ν : ℕ → ℝ) (Q : Finset ℕ) (y : ℝ), 2 ≤ y → (∀ p ∈ Q, y < p) →
      (∀ p ∈ Q, 0 ≤ ν p) → (∀ p ∈ Q, ν p ≤ (p : ℝ)⁻¹) →
      ∀ β₂ β₃ : ℕ → ℝ, (∀ p ∈ Q, |β₂ p| ≤ (p : ℝ)⁻¹) →
        (∀ p ∈ Q, β₃ p ^ 2 ≤ (p : ℝ)⁻¹ ^ 3) →
      (∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) *
        (Real.exp (v * |∑ p : ↥Q, (β₃ p * (((s p : ℕ) : ℝ) - 1) -
            β₂ p * (if s p = 1 then 1 else 0))|) *
          |∑ p : ↥Q, (β₃ p * (((s p : ℕ) : ℝ) - 1) -
            β₂ p * (if s p = 1 then 1 else 0))| ^ a)) ≤ K * y ^ (-a) := by
  classical
  set c : ℝ := 1 + v with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  refine ⟨(⌈a⌉₊.factorial : ℝ) * (2 * Real.exp (2 * (c ^ 2 / 2 + c * Real.exp c))), ?_⟩
  intro ν Q y hy hQ hν0 hν1 β₂ β₃ hβ₂ hβ₃
  have hy0 : 0 < y := by linarith
  have hw : ∀ s : ↥Q → Fin 3, 0 ≤ ∏ p : ↥Q, primeStateLaw ν p (s p) := fun s =>
    Finset.prod_nonneg fun p _ => primeStateLaw_nonneg ν p (hν0 p p.2)
      ((hν1 p p.2).trans (inv_le_one_of_one_le₀ (by linarith [hQ p p.2]))) (s p)
  set U : (↥Q → Fin 3) → ℝ := fun s => ∑ p : ↥Q, β₃ p * (((s p : ℕ) : ℝ) - 1) with hU
  set X : (↥Q → Fin 3) → ℝ := fun s => ∑ p : ↥Q, (p : ℝ)⁻¹ * (if s p = 1 then 1 else 0)
    with hX
  set G : ℝ → (↥Q → Fin 3) → ℝ := fun ε s => Real.exp (c * y * (ε * U s + X s)) with hG
  have hX0 : ∀ s, 0 ≤ X s := fun s => Finset.sum_nonneg fun p _ => by
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    split_ifs <;> simp [this]
  have hpoint : ∀ s : ↥Q → Fin 3,
      Real.exp (v * |∑ p : ↥Q, (β₃ p * (((s p : ℕ) : ℝ) - 1) -
            β₂ p * (if s p = 1 then 1 else 0))|) *
          |∑ p : ↥Q, (β₃ p * (((s p : ℕ) : ℝ) - 1) -
            β₂ p * (if s p = 1 then 1 else 0))| ^ a ≤
        (⌈a⌉₊.factorial : ℝ) * y ^ (-a) * (G 1 s + G (-1) s) := by
    intro s
    set E := ∑ p : ↥Q, (β₃ p * (((s p : ℕ) : ℝ) - 1) - β₂ p * (if s p = 1 then 1 else 0))
    have hEU : |E| ≤ |U s| + X s := by
      have hsplitE : E = U s - ∑ p : ↥Q, β₂ p * (if s p = 1 then 1 else 0) := by
        simp only [E, hU, Finset.sum_sub_distrib]
      have hB : |∑ p : ↥Q, β₂ p * (if s p = 1 then 1 else 0)| ≤ X s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul]
        have h1 := hβ₂ p p.2
        split_ifs <;> simp [h1]
      rw [hsplitE]
      exact (abs_sub _ _).trans (by linarith)
    have hZ0 : 0 ≤ |U s| + X s := add_nonneg (abs_nonneg _) (hX0 s)
    have hmono : Real.exp (v * |E|) * |E| ^ a ≤ Real.exp (v * (|U s| + X s)) * (|U s| + X s) ^ a :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEU hv))
        (Real.rpow_le_rpow (abs_nonneg _) hEU ha) (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_pos _).le
    refine hmono.trans ((exp_mul_mul_rpow_le (y := y) hv ha (by linarith) hZ0).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 0 < G 1 s := Real.exp_pos _
    have h2 : 0 < G (-1) s := Real.exp_pos _
    rcases abs_cases (U s) with ⟨h, _⟩ | ⟨h, _⟩
    · have : Real.exp ((1 + v) * y * (|U s| + X s)) = G 1 s := by
        rw [hG, h, ← hc]; ring_nf
      linarith
    · have : Real.exp ((1 + v) * y * (|U s| + X s)) = G (-1) s := by
        rw [hG, h, ← hc]; ring_nf
      linarith
  have hGsum : ∀ ε : ℝ, ε ^ 2 = 1 →
      (∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) * G ε s) ≤
        Real.exp (2 * (c ^ 2 / 2 + c * Real.exp c)) := fun ε hε =>
    sum_prod_primeStateLaw_mul_exp_le ν Q hy hc0 hε hQ hν0 hν1 β₃ hβ₃
  calc
    _ ≤ ∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) *
        ((⌈a⌉₊.factorial : ℝ) * y ^ (-a) * (G 1 s + G (-1) s)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (hw s)
    _ = (⌈a⌉₊.factorial : ℝ) * y ^ (-a) *
        ((∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) * G 1 s) +
          ∑ s : ↥Q → Fin 3, (∏ p : ↥Q, primeStateLaw ν p (s p)) * G (-1) s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ ≤ (⌈a⌉₊.factorial : ℝ) * y ^ (-a) *
        (Real.exp (2 * (c ^ 2 / 2 + c * Real.exp c)) +
          Real.exp (2 * (c ^ 2 / 2 + c * Real.exp c))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (hGsum 1 (by norm_num)) (hGsum (-1) (by norm_num))
    _ = _ := by ring

private theorem finitePrimeExpectation_ofReal (nu : ℕ → ℝ) (S P : Finset ℕ) (eta : ℕ → ℂ)
    (A : (ℕ → ℂ) → ℝ) :
    finitePrimeExpectation nu S eta P (fun ξ : ℕ → ℂ => (A ξ : ℂ)) =
      ↑(∑ s : (P \ S : Finset ℕ) → Fin 3,
        A (finitePrimeExtension S eta P s) *
          ∏ p : (P \ S : Finset ℕ), primeStateLaw nu p (s p)) := by
  unfold finitePrimeExpectation
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]

/-- The model integral of a real integrand depending only on the coordinates in a finite set
of primes `P` is the finite expectation over the states on `P \ S`. -/
private theorem integral_primeModelMeasure_eq_sum (nu : ℕ → ℝ) (S P : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (hP : ∀ p ∈ P, p.Prime)
    (A : (ℕ → ℂ) → ℝ)
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → A ξ = A ξ') :
    (∫ ω, A (decodePrimeState ω) ∂(primeModelMeasure nu S eta hnu heta)) =
      ∑ s : (P \ S : Finset ℕ) → Fin 3,
        A (finitePrimeExtension S eta P s) *
          ∏ p : (P \ S : Finset ℕ), primeStateLaw nu p (s p) := by
  have hcc := integral_primeModelMeasure_eq_finitePrimeExpectation nu S eta hnu heta P hP
    (fun ξ : ℕ → ℂ => (A ξ : ℂ)) (fun ξ ξ' hξ => congrArg (fun x : ℝ => (x : ℂ)) (hA ξ ξ' hξ))
  have hcv := integral_ofReal (𝕜 := ℂ) (μ := (primeModelMeasure nu S eta hnu heta))
    (f := fun ω : ℕ → Fin 3 => A (decodePrimeState ω))
  rw [finitePrimeExpectation_ofReal nu S P eta A] at hcc
  exact Complex.ofReal_injective (hcv.symm.trans hcc)

/-- The per-prime state identity: at `x = i - 1 ∈ {-1, 0, 1}`,
`β₂ (x² - 1) + β₃ x³ = β₃ x - β₂ 1_{x = 0}`. -/
private theorem state_correction_identity (β₂ β₃ : ℝ) (i : Fin 3) :
    (β₂ : ℂ) * ((((i : ℕ) : ℂ) - 1) ^ 2 - 1) + (β₃ : ℂ) * (((i : ℕ) : ℂ) - 1) ^ 3 =
      ((β₃ * (((i : ℕ) : ℝ) - 1) - β₂ * (if i = 1 then 1 else 0) : ℝ) : ℂ) := by
  fin_cases i <;> simp <;> ring

/-- Weighted correction moments. For fixed `v, a ≥ 0` there is a constant `C_{v,a}` (depending on
nothing else) such that for every newform `f`, prime set `S`, prescribed states `η` in
`{-1,0,1}`, every `z ≥ y ≥ 5`, `σ ≥ 1/2`, and under either zero-mass law
(`ν^int(p) = 1/p` or `ν^sf(p) = 1/(p+1)`),
`E_ν(e^{v|W(σ;y,z)|} |W(σ;y,z)|^a) ≤ C_{v,a} y^{-a}`. The expectation is the model norm
`‖·‖_{1,ν}` of the nonnegative function `e^{v|W|}|W|^a` of the state, where `W(σ;y,z)` is the
correction polynomial evaluated at the state through the multiplicative state. -/
theorem correctionPolynomial_exp_moment (hRP : RamanujanPetersson) (v a : ℝ) (hv : 0 ≤ v)
    (ha : 0 ≤ a) : ∃ C : ℝ, ∀ (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ) (nu : ℕ → ℝ)
      (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
      (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)),
      (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ (sigma y z : ℝ), 5 ≤ y → y ≤ z → 1 / 2 ≤ sigma →
        modelNorm nu S eta hnu heta 1
            (fun xi =>
              (((Real.exp (v * ‖finitePolynomialEval (correctionPolynomial f S sigma y z)
                    (multiplicativeState xi)‖) *
                  ‖finitePolynomialEval (correctionPolynomial f S sigma y z)
                    (multiplicativeState xi)‖ ^ a : ℝ)) : ℂ)) ≤
          C * y ^ (-a) := by
  classical
  obtain ⟨K, hK⟩ := exists_correction_moment_bound hv ha
  refine ⟨K, ?_⟩
  intro f S eta nu hnu heta hlaw sigma y z hy hyz hσ
  set F := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) with hF
  set β₂ : ℕ → ℝ := fun p => quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma)) with hβ₂
  set β₃ : ℕ → ℝ := fun p => cubicLogCoeff f p * (p : ℝ) ^ (-(3 * sigma)) with hβ₃
  set W : (ℕ → ℂ) → ℂ := fun ξ =>
    finitePolynomialEval (correctionPolynomial f S sigma y z) (multiplicativeState ξ) with hW
  have hFmem : ∀ p ∈ F, p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z := fun p hp =>
    (Finset.mem_filter.1 hp).2
  have hWeval : ∀ ξ, W ξ = ∑ p ∈ F,
      ((β₂ p : ℂ) * (ξ p ^ 2 - 1) + (β₃ p : ℂ) * ξ p ^ 3) := by
    intro ξ
    simp only [hW]
    rw [correctionPolynomial, finitePolynomialEval_add, finitePolynomialEval_single,
      multiplicativeState_apply_zero,
      mul_one, finitePolynomialEval_finsetSum, quadraticDrift, Complex.ofReal_sum,
        ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (hFmem p hp).1
    rw [finitePolynomialEval_add, finitePolynomialEval_single, finitePolynomialEval_single,
      multiplicativeState_prime_pow ξ hpp, multiplicativeState_prime_pow ξ hpp]
    simp only [β₂, β₃]
    ring
  set g : (ℕ → ℂ) → ℝ := fun ξ => Real.exp (v * ‖W ξ‖) * ‖W ξ‖ ^ a with hg
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hmodel : modelNorm nu S eta hnu heta 1 (fun ξ => ((g ξ : ℝ) : ℂ)) =
      ∫ ω, g (decodePrimeState ω) ∂(primeModelMeasure nu S eta hnu heta) := by
    rw [modelNorm]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, div_one]
    congr 1
    funext ω
    exact abs_of_nonneg (hg0 _)
  have hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ F, ξ p = ξ' p) → g ξ = g ξ' := by
    intro ξ ξ' h
    have : W ξ = W ξ' := by
      rw [hWeval, hWeval]
      exact Finset.sum_congr rfl fun p hp => by rw [h p hp]
    simp only [hg, this]
  change modelNorm nu S eta hnu heta 1 (fun ξ => ((g ξ : ℝ) : ℂ)) ≤ K * y ^ (-a)
  rw [hmodel, integral_primeModelMeasure_eq_sum nu S F eta hnu heta (fun p hp => (hFmem p hp).1) g
    hA]
  -- evaluate `g` at the extended states
  have hFS : F \ S = F := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_left.2 fun p hp hS => (hFmem p hp).2.1 hS)
  have hWext : ∀ s : (F \ S : Finset ℕ) → Fin 3, W (finitePrimeExtension S eta F s) =
      ((∑ p : (F \ S : Finset ℕ), (β₃ p * (((s p : ℕ) : ℝ) - 1) -
        β₂ p * (if s p = 1 then 1 else 0)) : ℝ) : ℂ) := by
    intro s
    have hre : ∀ h : ℕ → ℂ, ∑ p ∈ F, h p = ∑ p : (F \ S : Finset ℕ), h p := fun h => by
      rw [Finset.sum_coe_sort, hFS]
    rw [hWeval, Complex.ofReal_sum, hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hext : finitePrimeExtension S eta F s p = (((s p : Fin 3) : ℕ) : ℂ) - 1 := by
      simp [finitePrimeExtension, p.2]
    rw [hext]
    exact state_correction_identity (β₂ p) (β₃ p) (s p)
  have hsum_eq : ∀ s : (F \ S : Finset ℕ) → Fin 3,
      g (finitePrimeExtension S eta F s) * ∏ p : (F \ S : Finset ℕ), primeStateLaw nu p (s p) =
        (∏ p : (F \ S : Finset ℕ), primeStateLaw nu p (s p)) *
          (Real.exp (v * |∑ p : (F \ S : Finset ℕ), (β₃ p * (((s p : ℕ) : ℝ) - 1) -
              β₂ p * (if s p = 1 then 1 else 0))|) *
            |∑ p : (F \ S : Finset ℕ), (β₃ p * (((s p : ℕ) : ℝ) - 1) -
              β₂ p * (if s p = 1 then 1 else 0))| ^ a) := by
    intro s
    simp only [hg, hWext s, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [Finset.sum_congr rfl fun s _ => hsum_eq s]
  -- the hypotheses of the finite bound
  have hQ : ∀ p ∈ F \ S, p.Prime ∧ p ∉ S ∧ y < (p : ℝ) := fun p hp => by
    rw [hFS] at hp
    exact ⟨(hFmem p hp).1, (hFmem p hp).2.1, (hFmem p hp).2.2.1⟩
  refine hK nu (F \ S) y (by linarith) (fun p hp => (hQ p hp).2.2)
    (fun p hp => (hnu p (hQ p hp).1 (hQ p hp).2.1).1)
    (fun p hp => zeroMass_le_inv hlaw (hQ p hp).1) β₂ β₃ ?_ ?_
  · intro p hp
    have hpp := (hQ p hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hlam := abs_normalizedHeckeCoeff_prime_le_two hRP f hpp
    have hb : |quadraticLogCoeff f p| ≤ 1 := by
      rw [quadraticLogCoeff, abs_le]
      have := sq_abs (normalizedHeckeCoeff f p)
      have h0 := abs_nonneg (normalizedHeckeCoeff f p)
      constructor <;> nlinarith
    have hr : (p : ℝ) ^ (-(2 * sigma)) ≤ (p : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    simp only [hβ₂, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    calc |quadraticLogCoeff f p| * (p : ℝ) ^ (-(2 * sigma)) ≤ 1 * (p : ℝ)⁻¹ :=
          mul_le_mul hb hr (Real.rpow_nonneg (Nat.cast_nonneg p) _) zero_le_one
      _ = _ := one_mul _
  · intro p hp
    have hpp := (hQ p hp).1
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hlam := abs_normalizedHeckeCoeff_prime_le_two hRP f hpp
    have hb : cubicLogCoeff f p ^ 2 ≤ 1 := by
      rw [cubicLogCoeff]
      obtain ⟨h1, h2⟩ := abs_le.1 hlam
      set x := normalizedHeckeCoeff f p
      have hu : x - x ^ 3 / 3 ≤ 2 / 3 := by nlinarith [sq_nonneg (x - 1)]
      have hl : -(2 / 3) ≤ x - x ^ 3 / 3 := by nlinarith [sq_nonneg (x + 1)]
      nlinarith
    have hr : ((p : ℝ) ^ (-(3 * sigma))) ^ 2 ≤ (p : ℝ)⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_neg_one, ← Real.rpow_natCast,
        ← Real.rpow_mul hp0]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
    simp only [hβ₃, mul_pow]
    calc cubicLogCoeff f p ^ 2 * ((p : ℝ) ^ (-(3 * sigma))) ^ 2 ≤ 1 * (p : ℝ)⁻¹ ^ 3 :=
          mul_le_mul hb hr (sq_nonneg _) zero_le_one
      _ = _ := one_mul _

end AnalyticRankExpDecay
