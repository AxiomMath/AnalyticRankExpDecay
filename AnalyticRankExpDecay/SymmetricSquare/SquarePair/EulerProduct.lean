module

public import Mathlib.NumberTheory.LSeries.Convolution

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.TypeStar

/-!
# Euler products of square-pair series

Tools for the Euler products of the square-pair series of `SquarePair/Bounds` and
`SecondMoment/Majorization`, independent of modular forms. The divisor bound `d(n) ≤ C_ε n^ε`
is proved from the prime-power estimate `k + 1 ≤ C p^{kε}`. For polynomials `Q_p` of degree at
most four with `Q_p(0) = 1` and no zero in the open unit disc, `Q_p(p^{-z})^{±1} = 1 + O(p^{-σ})`
for `Re z = σ > 1`, so the local factors are multipliable over the primes. The remaining lemmas
are the local generating series used to compute the Euler factors of the pair series.

## Main results

* `SquarePair.card_divisors_le_rpow`: `d(n) ≤ C_ε n^ε`;
* `SquarePair.poly_eval_bounds`, `SquarePair.multipliable_poly_primes`: bounds for `Q(x)^{±1} - 1`
  and multipliability of `p ↦ Q_p(p^{-z})^{±1}` for `Re z > 1`;
* `SquarePair.hasSum_pair_convolution`: a pair series whose weight depends only on the product
  `n₁ n₂` is the series of the weighted Dirichlet convolution;
* `SquarePair.hasSum_recurrence`, `SquarePair.hasSum_even_part`,
  `SquarePair.hasSum_density_weight`: the generating series of a two-term recurrence, its even
  part, and the weighted local sum;
* `SquarePair.summable_pair_of_fiber`: summability of a nonnegative pair series from the
  summability of its fibres `n₁ n₂ = N`.
-/

@[expose] public section

open Filter Topology Set

namespace AnalyticRankExpDecay.SquarePair

theorem nat_succ_le_rpow (ε : ℝ) (hε : 0 < ε) (k : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ((k : ℝ) + 1) ≤ max 1 (1 / (ε * Real.log 2)) * p ^ ((k : ℝ) * ε) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 1 / (ε * Real.log 2) ≤ B := le_max_right _ _
  have h2 : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ p ^ ((k : ℝ) * ε) :=
    Real.rpow_le_rpow (by norm_num) hp (by positivity)
  have h3 : 1 + (k : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * ((k : ℝ) * ε))
    nlinarith
  have h4 : B * (ε * Real.log 2) ≥ 1 := by
    have := mul_le_mul_of_nonneg_right hB2 (by positivity : (0:ℝ) ≤ ε * Real.log 2)
    rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
  have hk : (0 : ℝ) ≤ k := by positivity
  calc ((k : ℝ) + 1) ≤ B * (1 + (k : ℝ) * ε * Real.log 2) := by nlinarith
    _ ≤ B * p ^ ((k : ℝ) * ε) := by gcongr; linarith

theorem nat_succ_le_rpow_large (ε : ℝ) (hε : 0 < ε) (k : ℕ) {p : ℝ}
    (hp : (2 : ℝ) ^ (1 / ε) ≤ p) : ((k : ℝ) + 1) ≤ p ^ ((k : ℝ) * ε) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h1 : (2 : ℝ) ≤ p ^ ε := by
    have := Real.rpow_le_rpow (by positivity) hp hε.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at this
  have h2 : (2 : ℝ) ^ k ≤ (p ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
  have e : (p ^ ε) ^ k = p ^ ((k : ℝ) * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, mul_comm]
  rw [e] at h2
  have h3 : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  linarith

/-- **Divisor bound**: `d(n) ≤ C_ε n^ε`. -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set B := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  set T : ℝ := (2 : ℝ) ^ (1 / ε)
  refine ⟨B ^ ⌈T⌉₊, by positivity, fun n hn => ?_⟩
  classical
  set Bp : ℕ → ℝ := fun p : ℕ => if (p : ℝ) < T then B else 1
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      Bp p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h : (p : ℝ) < T
    · simp only [Bp, ite_eq_left h]; exact nat_succ_le_rpow ε hε _ hp2
    · simp only [Bp, ite_eq_right h, one_mul]; exact nat_succ_le_rpow_large ε hε _ (not_lt.mp h)
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]; push_cast; rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    refine Finset.prod_congr (by simp [Nat.support_factorization]) fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hBp : ∏ p ∈ n.primeFactors, Bp p ≤ B ^ ⌈T⌉₊ := by
    have : ∏ p ∈ n.primeFactors, Bp p = ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < T),
        B := by
      rw [Finset.prod_filter]
    rw [this, Finset.prod_const]
    refine pow_le_pow_right₀ hB1 ?_
    refine le_trans (Finset.card_le_card (t := Finset.range ⌈T⌉₊) ?_) (by simp)
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [Finset.mem_range]
    exact_mod_cast lt_of_lt_of_le hp.2 (Nat.le_ceil T)
  rw [hcard, hn']
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, (Bp p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, Bp p) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := Finset.prod_mul_distrib
    _ ≤ B ^ ⌈T⌉₊ * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
        gcongr

theorem multiset_prod_bounds (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) :
    ∀ rs : Multiset ℂ, (∀ r ∈ rs, 1 ≤ ‖r‖) →
      ‖(rs.map (fun r => 1 - x / r)).prod - 1‖ ≤ (2 ^ Multiset.card rs - 1) * ‖x‖ ∧
      ‖(rs.map (fun r => 1 - x / r)).prod‖ ≤ 2 ^ Multiset.card rs ∧
      (1 / 2) ^ Multiset.card rs ≤ ‖(rs.map (fun r => 1 - x / r)).prod‖ := by
  intro rs
  induction rs using Multiset.induction_on with
  | empty => intro _; simp
  | cons r rs ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := ih (fun r' hr' => hr r' (Multiset.mem_cons_of_mem hr'))
    have hr1 : 1 ≤ ‖r‖ := hr r (Multiset.mem_cons_self r rs)
    have hr0 : r ≠ 0 := fun h => by rw [h, norm_zero] at hr1; linarith
    have hxr : ‖x / r‖ ≤ ‖x‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) hr1
    set P := (rs.map (fun r => 1 - x / r)).prod
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have hx0 := norm_nonneg x
    have hP0 := norm_nonneg P
    have h2m : (1 : ℝ) ≤ 2 ^ Multiset.card rs := one_le_pow₀ (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · have : (1 - x / r) * P - 1 = (P - 1) - (x / r) * P := by ring
      rw [this]
      calc ‖(P - 1) - (x / r) * P‖ ≤ ‖P - 1‖ + ‖x / r‖ * ‖P‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        _ ≤ (2 ^ Multiset.card rs - 1) * ‖x‖ + ‖x‖ * 2 ^ Multiset.card rs := by
            gcongr
        _ = (2 ^ Multiset.card rs * 2 - 1) * ‖x‖ := by ring
    · rw [norm_mul]
      have : ‖1 - x / r‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
      calc ‖1 - x / r‖ * ‖P‖ ≤ 2 * 2 ^ Multiset.card rs := by gcongr
        _ = 2 ^ Multiset.card rs * 2 := by ring
    · rw [norm_mul]
      have : 1 / 2 ≤ ‖1 - x / r‖ := by
        have := norm_sub_norm_le (1 : ℂ) (x / r)
        rw [norm_one] at this; linarith
      calc (1 / 2 : ℝ) ^ Multiset.card rs * (1 / 2) ≤ ‖P‖ * ‖1 - x / r‖ := by
            gcongr
        _ = ‖1 - x / r‖ * ‖P‖ := by ring

/-- Bounds for a polynomial with constant term one and no zeros in the open unit disc. -/
theorem poly_eval_bounds (Q : Polynomial ℂ) (hdeg : Q.natDegree ≤ 4) (h0 : Q.eval 0 = 1)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) :
    ‖Q.eval x - 1‖ ≤ 15 * ‖x‖ ∧ 1 / 16 ≤ ‖Q.eval x‖ := by
  have hQ0 : Q ≠ 0 := fun h => by simp [h] at h0
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have hr : ∀ r ∈ Q.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    exact hroots r hlt ((Polynomial.mem_roots hQ0).mp hr)
  have hr0 : ∀ r ∈ Q.roots, r ≠ 0 := fun r hr' h => by
    have := hr r hr'; rw [h, norm_zero] at this; linarith
  have heval : ∀ y : ℂ, Q.eval y = Q.leadingCoeff * (Q.roots.map (fun r => y - r)).prod := by
    intro y
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl (fun r _ => ?_)
    simp
  have hform : Q.eval x = (Q.roots.map (fun r => 1 - x / r)).prod := by
    have e0 : (1 : ℂ) = Q.leadingCoeff * (Q.roots.map (fun r => 0 - r)).prod := by
      rw [← h0, heval 0]
    rw [heval x]
    have : (Q.roots.map (fun r => 1 - x / r)) = Q.roots.map (fun r => (x - r) / (0 - r)) := by
      refine Multiset.map_congr rfl (fun r hr' => ?_)
      have := hr0 r hr'
      field_simp; ring
    rw [this, Multiset.prod_map_div]
    have hd : (Multiset.map (fun r => 0 - r) Q.roots).prod ≠ 0 := by
      intro h; rw [h, mul_zero] at e0; exact one_ne_zero e0
    rw [eq_div_iff hd]
    linear_combination (-(Multiset.map (fun r => x - r) Q.roots).prod) * e0
  obtain ⟨h1, -, h3⟩ := multiset_prod_bounds x hx Q.roots hr
  have hcard : Multiset.card Q.roots ≤ 4 := (Polynomial.card_roots' Q).trans hdeg
  rw [hform]
  constructor
  · refine h1.trans ?_
    gcongr
    have : (2 : ℝ) ^ Multiset.card Q.roots ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hcard
    norm_num at this ⊢; linarith
  · refine le_trans ?_ h3
    have : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2) ^ Multiset.card Q.roots :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    norm_num at this ⊢; linarith

/-- Euler products of polynomial factors (and of their inverses) converge for `Re z > 1`. -/
theorem multipliable_poly_primes (Q : Nat.Primes → Polynomial ℂ)
    (hdeg : ∀ p, (Q p).natDegree ≤ 4) (h0 : ∀ p, (Q p).eval 0 = 1)
    (hroots : ∀ p (z : ℂ), ‖z‖ < 1 → (Q p).eval z ≠ 0) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (fun p : Nat.Primes => (Q p).eval ((p : ℂ) ^ (-z))) ∧
      Multipliable (fun p : Nat.Primes => ((Q p).eval ((p : ℂ) ^ (-z)))⁻¹) := by
  have hnorm : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-z)‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
    intro p
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]; simp
  have hhalf : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
    intro p
    rw [hnorm, Real.rpow_neg (by positivity)]
    have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ z.re := by
      calc (2 : ℝ) ≤ (p : ℕ) := h2
        _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((p : ℕ) : ℝ) ^ z.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hz.le
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
  have hsum : Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-z)‖) := by
    have : Summable (fun n : ℕ => ((n : ℝ) ^ z.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hz
    have h := this.subtype (fun n => n.Prime)
    refine h.congr (fun p => ?_)
    exact ((hnorm p).trans (Real.rpow_neg (Nat.cast_nonneg _) _)).symm
  constructor
  · have := multipliable_one_add_of_summable (f := fun p : Nat.Primes =>
      (Q p).eval ((p : ℂ) ^ (-z)) - 1) ?_
    · simpa using this
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hsum.mul_left 15)
      exact (poly_eval_bounds (Q p) (hdeg p) (h0 p) (hroots p) _ (hhalf p)).1
  · have := multipliable_one_add_of_summable (f := fun p : Nat.Primes =>
      ((Q p).eval ((p : ℂ) ^ (-z)))⁻¹ - 1) ?_
    · simpa using this
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hsum.mul_left 240)
      obtain ⟨b1, b2⟩ := poly_eval_bounds (Q p) (hdeg p) (h0 p) (hroots p) _ (hhalf p)
      set q := (Q p).eval ((p : ℂ) ^ (-z))
      have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at b2; norm_num at b2
      have : q⁻¹ - 1 = (1 - q) / q := by field_simp
      rw [this, norm_div, norm_sub_rev]
      rw [div_le_iff₀ (norm_pos_iff.mpr hq0)]
      calc ‖q - 1‖ ≤ 15 * ‖((p : ℕ) : ℂ) ^ (-z)‖ := b1
        _ = 240 * ‖((p : ℕ) : ℂ) ^ (-z)‖ * (1 / 16) := by ring
        _ ≤ 240 * ‖((p : ℕ) : ℂ) ^ (-z)‖ * ‖q‖ := by gcongr

theorem term_zero_eq (a : ℕ → ℂ) (ha0 : a 0 = 0) : LSeries.term a 0 = a := by
  funext n
  rw [LSeries.term_def]
  split_ifs with h
  · rw [h, ha0]
  · simp

/-- A pair series whose weight depends only on the product is a series of convolutions. -/
theorem hasSum_pair_convolution (w a b : ℕ → ℂ) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hsum : Summable (fun x : ℕ × ℕ => w (x.1 * x.2) * (a x.1 * b x.2))) :
    HasSum (fun N => w N * LSeries.convolution a b N)
      (∑' x : ℕ × ℕ, w (x.1 * x.2) * (a x.1 * b x.2)) := by
  have h := hsum.hasSum.tsum_fiberwise (fun x : ℕ × ℕ => x.1 * x.2)
  refine h.congr_fun ?_
  intro N
  have e1 : (∑' y : ↑((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {N}),
      w ((y : ℕ × ℕ).1 * (y : ℕ × ℕ).2) * (a (y : ℕ × ℕ).1 * b (y : ℕ × ℕ).2)) =
      ∑' y : ↑((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {N}),
        w N * (a (y : ℕ × ℕ).1 * b (y : ℕ × ℕ).2) := by
    congr 1 with y
    have := y.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    rw [this]
  rw [e1, tsum_mul_left]
  congr 1
  have := congrFun (LSeries.term_convolution' a b 0) N
  rw [term_zero_eq a ha0, term_zero_eq b hb0] at this
  rw [← this, LSeries.term_def]
  split_ifs with hN
  · subst hN; simp
  · simp

theorem summable_norm_coeff_pow (α : ℕ → ℂ) (hα : ∀ i, ‖α i‖ ≤ i + 1) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun i => ‖α i * x ^ i‖) := by
  have h1 : Summable (fun i : ℕ => ((i : ℝ) ^ 1 * ‖x‖ ^ i)) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hx)
  have h2 : Summable (fun i : ℕ => ‖x‖ ^ i) := summable_geometric_of_lt_one (norm_nonneg _) hx
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (h1.add h2)
  rw [norm_mul, norm_pow, pow_one]
  have := hα i
  nlinarith [pow_nonneg (norm_nonneg x) i]

/-- The generating function of a sequence satisfying a two-term recurrence. -/
theorem hasSum_recurrence (α : ℕ → ℂ) (l ε : ℂ) (h0 : α 0 = 1) (h1 : α 1 = l)
    (hrec : ∀ i, α (i + 2) = l * α (i + 1) - ε * α i) (hα : ∀ i, ‖α i‖ ≤ i + 1)
    {x : ℂ} (hx : ‖x‖ < 1) :
    (1 - l * x + ε * x ^ 2) ≠ 0 ∧ HasSum (fun i => α i * x ^ i) (1 - l * x + ε * x ^ 2)⁻¹ := by
  set f : ℕ → ℂ := fun i => α i * x ^ i
  have hs : Summable f := (summable_norm_coeff_pow α hα hx).of_norm
  set G := ∑' i, f i
  have hG : HasSum f G := hs.hasSum
  have hG1 : HasSum (fun n => f (n + 1)) (G - f 0) := by
    have := (hasSum_nat_add_iff' (f := f) (g := G) 1).mpr hG
    simpa using this
  have hG2 : HasSum (fun n => f (n + 2)) (G - (f 0 + f 1)) := by
    have := (hasSum_nat_add_iff' (f := f) (g := G) 2).mpr hG
    simpa [Finset.sum_range_succ] using this
  have hG2' : HasSum (fun n => f (n + 2)) (l * x * (G - f 0) - ε * x ^ 2 * G) := by
    have := (hG1.mul_left (l * x)).sub (hG.mul_left (ε * x ^ 2))
    refine this.congr_fun (fun n => ?_)
    simp only [f, hrec]
    ring
  have heq := hG2.unique hG2'
  simp only [f, h0, h1, pow_zero, pow_one, mul_one] at heq
  have hQ : (1 - l * x + ε * x ^ 2) * G = 1 := by linear_combination heq
  have hQ0 : (1 - l * x + ε * x ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one hQ
  refine ⟨hQ0, ?_⟩
  have hGQ : G = (1 - l * x + ε * x ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hQ
  rw [← hGQ]
  exact hG

/-- The even part of a product of two power series. -/
theorem hasSum_even_part (α β : ℕ → ℂ) (x y A B A' B' : ℂ)
    (hα : Summable (fun i => ‖α i * x ^ i‖)) (hβ : Summable (fun i => ‖β i * y ^ i‖))
    (hA : HasSum (fun i => α i * x ^ i) A) (hB : HasSum (fun i => β i * y ^ i) B)
    (hA' : HasSum (fun i => α i * (-x) ^ i) A') (hB' : HasSum (fun i => β i * (-y) ^ i) B') :
    HasSum (fun e : ℕ => if Even e then
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e, (α ij.1 * x ^ ij.1) * (β ij.2 *
            y ^ ij.2) else 0)
      ((A * B + A' * B') / 2) := by
  have hα' : Summable (fun i => ‖α i * (-x) ^ i‖) :=
    hα.congr (fun i => by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg])
  have hβ' : Summable (fun i => ‖β i * (-y) ^ i‖) :=
    hβ.congr (fun i => by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg])
  have c1 : HasSum (fun e : ℕ =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e, (α ij.1 * x ^ ij.1) * (β ij.2 * y ^ ij.2)) (A *
          B) := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hα hβ
    rw [hA.tsum_eq, hB.tsum_eq] at this
    rw [this]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hα hβ).of_norm.hasSum
  have c2 : HasSum (fun e : ℕ =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e, (α ij.1 * (-x) ^ ij.1) * (β ij.2 *
          (-y) ^ ij.2)) (A' * B') := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hα' hβ'
    rw [hA'.tsum_eq, hB'.tsum_eq] at this
    rw [this]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hα' hβ').of_norm.hasSum
  have := (c1.add c2).div_const 2
  refine this.congr_fun (fun e => ?_)
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal e,
      (α ij.1 * (-x) ^ ij.1) * (β ij.2 * (-y) ^ ij.2) =
        (-1) ^ e * ((α ij.1 * x ^ ij.1) * (β ij.2 * y ^ ij.2)) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [neg_pow x, neg_pow y, ← hij, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  split_ifs with he
  · rw [he.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

/-- The local square-density weighting of an even series. -/
theorem hasSum_density_weight (T : ℕ → ℂ) (E q : ℂ) (hT0 : T 0 = 1)
    (hE : HasSum (fun e : ℕ => if Even e then T e else 0) E) :
    HasSum (fun e : ℕ => if Even e then (if e = 0 then 1 else (1 - q)) * T e else 0)
      (1 + (1 - q) * (E - 1)) := by
  have h := (hE.mul_left (1 - q)).add (hasSum_ite_eq (0 : ℕ) q)
  have : 1 + (1 - q) * (E - 1) = (1 - q) * E + q := by ring
  rw [this]
  refine h.congr_fun (fun e => ?_)
  by_cases he0 : e = 0
  · subst he0; simp [hT0]
  · simp only [he0, ite_false, add_zero]
    split_ifs <;> ring

/-- The products of a family and of its pointwise inverse are inverse to each other. -/
theorem hasProd_mul_inv_eq_one {ι : Type*} {f : ι → ℂ} {a b : ℂ} (ha : HasProd f a)
    (hb : HasProd (fun i => (f i)⁻¹) b) (hf : ∀ i, f i ≠ 0) : a * b = 1 := by
  have h := ha.mul hb
  have e : (fun i => f i * (f i)⁻¹) = fun _ => (1 : ℂ) := by
    funext i; exact mul_inv_cancel₀ (hf i)
  rw [e] at h
  exact h.unique hasProd_one

/-- Replacing finitely many nonzero factors by `1`. -/
theorem hasProd_ite_finset {ι : Type*} [DecidableEq ι] {f : ι → ℂ} {a : ℂ} (ha : HasProd f a)
    (s : Finset ι) (hf : ∀ i ∈ s, f i ≠ 0) :
    HasProd (fun i => if i ∈ s then 1 else f i) (a * (∏ i ∈ s, f i)⁻¹) := by
  have hg : HasProd (fun i => if i ∈ s then (f i)⁻¹ else 1) (∏ i ∈ s, (f i)⁻¹) := by
    have := hasProd_prod_of_ne_finset_one (f := fun i => if i ∈ s then (f i)⁻¹ else 1) (s := s)
      (L := SummationFilter.unconditional ι) (fun i hi => by simp [hi])
    convert this using 1
    exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  have h := ha.mul hg
  rw [Finset.prod_inv_distrib] at h
  refine h.congr_fun fun i => ?_
  by_cases hi : i ∈ s
  · simp [hi, mul_inv_cancel₀ (hf i hi)]
  · simp [hi]

/-- Summability of a nonnegative pair function from summability of its sums over the factor
pairs of each `N`. -/
theorem summable_pair_of_fiber (g : ℕ × ℕ → ℝ) (hg : 0 ≤ g) (hg0 : ∀ k, g (0, k) = 0)
    (hg0' : ∀ k, g (k, 0) = 0)
    (hsum : Summable (fun N : ℕ => ∑ x ∈ N.divisorsAntidiagonal, g x)) : Summable g := by
  have hpart := summable_partition hg (s := fun N : ℕ => (fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {N})
    (fun x => ⟨x.1 * x.2, rfl, fun j hj => hj.symm⟩)
  have hfib : ∀ N : ℕ, N ≠ 0 →
      ((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {N}) = ↑(N.divisorsAntidiagonal) := by
    intro N hN; ext x; simp [hN]
  have hzero : ∀ x ∈ ((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {0}), g x = 0 := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero] at hx
    rcases hx with h | h
    · rw [show x = (0, x.2) from Prod.ext h rfl]; exact hg0 _
    · rw [show x = (x.1, 0) from Prod.ext rfl h]; exact hg0' _
  refine hpart.mpr ⟨fun N => ?_, ?_⟩
  · by_cases hN : N = 0
    · subst hN
      exact (summable_zero).congr fun i => (hzero i.1 i.2).symm
    · rw [hfib N hN]
      exact (N.divisorsAntidiagonal.finite_toSet.summable _)
  · refine hsum.congr fun N => ?_
    by_cases hN : N = 0
    · subst hN
      simp only [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
      symm
      have : ∀ i : ↑((fun x : ℕ × ℕ => x.1 * x.2) ⁻¹' {0}), g ↑i = 0 := fun i => hzero i.1 i.2
      simp [this]
    · rw [hfib N hN, Finset.tsum_subtype']

end AnalyticRankExpDecay.SquarePair

end
