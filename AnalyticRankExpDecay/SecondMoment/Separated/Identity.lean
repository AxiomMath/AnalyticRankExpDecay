module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Data.Rat.Squarefree

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.SecondMoment.DeletedFE.ContourShift
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.GaussEuler.Factorization
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Separated.InnerIntegral
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The exact separated Poisson–Mellin identity

The nonzero-frequency term `𝒯_h(X, N, t)` of the Poisson expansion of the Li mean square equals a
sum, over dyadic `R₁, R₂ ≤ 4N` and four length copies `ℓ₁, ℓ₂ ∈ {-1, 0, 1, 2}`, of triple vertical
integrals of the cosine Mellin kernel against the residual smoothing and two Li polynomials. Each
triple integral is a finite sum of values of `ℱ₂(F_Li)` (`separated_tripleIntegral_eq`); the dyadic
and four-copy partitions of unity remove the `R, ℓ` sums on the coupled support; regrouping by
`m = r n`, the decomposition `k = k₁ k₂²` of the frequencies and Möbius inversion of the residual
coefficients (`sum_gaussResidualCoeff_mul_twistedHeckeCoeff`) recover the Gauss sums of `𝒯_h`.

## Main results

* `liNonzeroTerm_eq_separated`: the exact separated Poisson–Mellin identity.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-! ### The dyadic and four-copy partitions -/

private lemma mem_Ioo_of_liCutoff_ne_zero {x : ℝ} (hx : liCutoff x ≠ 0) : 3 / 4 < x ∧ x < 2 := by
  constructor
  · by_contra h; exact hx (liCutoff_eq_zero_of_le (le_of_not_gt h))
  · by_contra h; exact hx (liCutoff_eq_zero_of_ge (le_of_not_gt h))

/-- The dyadic set `{j : 2^j ≤ 4N}` of the statement. -/
private noncomputable def dyadicExponents (N : ℝ) : Finset ℕ :=
  (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N)

private lemma sum_liCutoff_liSeparatedLength (N R n : ℝ) (hN : 0 < N) (hR : 0 < R) :
    ∑ ℓ ∈ ({-1, 0, 1, 2} : Finset ℤ), liCutoff (n / liSeparatedLength N R ℓ) =
      liSeparationCutoff (n * R / N) := by
  unfold liSeparatedLength liSeparationCutoff
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have e : ∀ ℓ : ℤ, n / (N / ((2 : ℝ) ^ (ℓ : ℝ) * R)) = (2 : ℝ) ^ (ℓ : ℝ) * (n * R / N) := by
    intro ℓ; field_simp
  rw [e, e, e, e]
  norm_num
  ring_nf

/-- **The dyadic and four-copy partitions** on the coupled support. -/
private lemma liCutoff_mul_sum_dyadic_partition {N : ℝ} (hN : 1 ≤ N) {r n : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) :
    liCutoff ((r : ℝ) * n / N) * ∑ j ∈ dyadicExponents N, ∑ ℓ ∈ ({-1, 0, 1, 2} : Finset ℤ),
      liCutoff ((r : ℝ) / (2 : ℝ) ^ j) *
        liCutoff ((n : ℝ) / liSeparatedLength N ((2 : ℝ) ^ j) ℓ) = liCutoff ((r : ℝ) * n / N) := by
  by_cases hG : liCutoff ((r : ℝ) * n / N) = 0
  · rw [hG, zero_mul]
  have hN0 : 0 < N := by linarith
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrn := (mem_Ioo_of_liCutoff_ne_zero hG).2
  have hr2 : (r : ℝ) < 2 * N := by
    rw [div_lt_iff₀ hN0] at hrn; nlinarith
  have hinner : ∀ j : ℕ, ∑ ℓ ∈ ({-1, 0, 1, 2} : Finset ℤ),
      liCutoff ((r : ℝ) / (2 : ℝ) ^ j) * liCutoff ((n : ℝ) / liSeparatedLength N ((2 : ℝ) ^ j) ℓ) =
      liCutoff ((r : ℝ) / (2 : ℝ) ^ j) := by
    intro j
    rw [← Finset.mul_sum, sum_liCutoff_liSeparatedLength N _ n hN0 (by positivity)]
    by_cases hj : liCutoff ((r : ℝ) / (2 : ℝ) ^ j) = 0
    · rw [hj, zero_mul]
    rw [liSeparationCutoff_eq_one (r := (r : ℝ)) (by linarith) (by positivity) hN0
      (mul_ne_zero hj hG), mul_one]
  simp_rw [hinner]
  have hpart := liCutoff_dyadic_hasSum (x := (r : ℝ)) hr0
  have hsupp : ∀ j ∉ dyadicExponents N, liCutoff ((r : ℝ) / 2 ^ j) = 0 := by
    intro j hj
    by_contra hne
    apply hj
    have h1 := (mem_Ioo_of_liCutoff_ne_zero hne).1
    have hpow : (2 : ℝ) ^ j < 4 * N := by
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith
    have hjlt : (j : ℝ) < 4 * N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_two_pow_self) hpow.le
    simp only [dyadicExponents, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpow.le⟩
    have := Nat.le_floor hjlt.le
    omega
  have h1 : ∑ j ∈ dyadicExponents N, liCutoff ((r : ℝ) / (2 : ℝ) ^ j) = 1 := by
    rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ) hsupp]; exact hpart.tsum_eq
  rw [h1, mul_one]

/-! ### Regrouping and the frequency decomposition -/

/-- Regrouping a double sum over `(r, n)` by the product `m = r n`. -/
private lemma sum_Icc_sum_Icc_eq_sum_divisorsAntidiagonal {M : Type*} [AddCommMonoid M]
    (φ : ℕ → ℕ → M) (B M0 : ℕ) (hM0 : M0 ≤ B)
    (hφ : ∀ r n, 1 ≤ r → 1 ≤ n → φ r n ≠ 0 → r * n ≤ M0) :
    ∑ r ∈ Finset.Icc 1 B, ∑ n ∈ Finset.Icc 1 B, φ r n =
      ∑ m ∈ Finset.Icc 1 M0, ∑ x ∈ m.divisorsAntidiagonal, φ x.2 x.1 := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun rn _ _ => ⟨rn.1 * rn.2, (rn.2, rn.1)⟩) ?_ ?_ ?_ ?_
  · intro rn hrn hne
    simp only [Finset.mem_product, Finset.mem_Icc] at hrn
    have hle := hφ rn.1 rn.2 hrn.1.1 hrn.2.1 hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hpos := Nat.mul_pos (show 0 < rn.1 by omega) (show 0 < rn.2 by omega)
    refine ⟨⟨hpos, hle⟩, by ring, by omega⟩
  · intro a ha _ b hb _ hab
    simp only [Sigma.mk.injEq] at hab
    obtain ⟨-, hab⟩ := hab
    have := (heq_iff_eq.mp hab)
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨hm1, hm2⟩, hxe, -⟩ := hx
    have h1 : x.2.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hxe; omega
    have h2 : x.2.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hxe; omega
    refine ⟨(x.2.2, x.2.1), ?_, hne, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      have : x.2.1 ≤ x.1 := hxe ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
      have : x.2.2 ≤ x.1 := hxe ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
      omega
    · obtain ⟨m, a, b⟩ := x
      simp only at hxe ⊢
      subst hxe
      rw [mul_comm]
  · intro rn _ _
    rfl

open Classical in
/-- The squarefree decomposition `k = k₁ k₂²` of the frequencies. -/
private noncomputable def squarefreeFrequencies (K : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => k ≠ 0 ∧ Squarefree k)

private lemma tsum_ne_zero_eq_sum_squarefree_mul_sq (f : ℤ → ℂ) {K : ℝ}
    (hf : ∀ k : ℤ, K < |(k : ℝ)| → f k = 0) :
    ∑' k : {k : ℤ // k ≠ 0}, f k.1 =
      ∑ k1 ∈ squarefreeFrequencies K, ∑ n ∈ Finset.range ⌊K⌋₊, f (k1 * ((n + 1 : ℕ) : ℤ) ^ 2) := by
  set T : Finset ℤ := (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => k ≠ 0)
  have h1 : ∑' k : {k : ℤ // k ≠ 0}, f k.1 = ∑ k ∈ T, f k := by
    rw [show (∑' k : {k : ℤ // k ≠ 0}, f k.1) = ∑' k : ({k : ℤ | k ≠ 0} : Set ℤ), f k from rfl,
      tsum_subtype ({k : ℤ | k ≠ 0}) f]
    rw [tsum_eq_sum (L := SummationFilter.unconditional ℤ) (s := T)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [T, Finset.mem_filter] at hk
      rw [Set.indicator_of_mem (by simpa using hk.2)]
    · intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_Icc, not_and] at hk
      by_cases hk0 : k = 0
      · rw [Set.indicator_of_notMem (by simpa using hk0)]
      rw [Set.indicator_of_mem (by simpa using hk0)]
      apply hf
      by_contra hle
      push Not at hle
      have : |k| ≤ ⌊K⌋ := by
        rw [Int.le_floor]; push_cast; exact hle
      have := hk (abs_le.mp this)
      exact hk0 (by simpa using this)
  rw [h1, ← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun kn _ _ => kn.1 * ((kn.2 + 1 : ℕ) : ℤ) ^ 2) ?_ ?_ ?_ ?_
  · intro kn hkn hne
    simp only [Finset.mem_product, squarefreeFrequencies, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at hkn
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    have hk0 : kn.1 * ((kn.2 + 1 : ℕ) : ℤ) ^ 2 ≠ 0 := mul_ne_zero hkn.1.2.1 (by positivity)
    refine ⟨?_, hk0⟩
    have : |kn.1 * ((kn.2 + 1 : ℕ) : ℤ) ^ 2| ≤ ⌊K⌋ := by
      by_contra hgt
      push Not at hgt
      apply hne
      apply hf
      have : (⌊K⌋ : ℝ) + 1 ≤ |((kn.1 * ((kn.2 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hgt
      linarith [Int.lt_floor_add_one K]
    exact abs_le.mp this
  · intro a ha _ b hb _ hab
    simp only [Finset.mem_product, squarefreeFrequencies, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] at ha hb
    have hq : ((a.2 + 1 : ℕ) : ℚ) ^ 2 * (a.1 : ℚ) = ((b.2 + 1 : ℕ) : ℚ) ^ 2 * (b.1 : ℚ) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hab
      push_cast at this ⊢
      linarith
    have h1 := Rat.sq_mul_squarefree_unique ha.1.2.2 hb.1.2.2 _ _ (by positivity) hq
    rw [h1] at hab
    have h2 : ((a.2 + 1 : ℕ) : ℤ) ^ 2 = ((b.2 + 1 : ℕ) : ℤ) ^ 2 :=
      mul_left_cancel₀ hb.1.2.1 hab
    have h3 : a.2 + 1 = b.2 + 1 := by
      have := (sq_eq_sq₀ (by positivity) (by positivity)).mp h2
      exact_mod_cast this
    exact Prod.ext h1 (by omega)
  · intro k hk hne
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨e, d, hed, hd⟩ := exists_sq_mul_squarefree k
    have he0 : e ≠ 0 := by rintro rfl; simp at hed; exact hk.2 hed.symm
    have hd0 : d ≠ 0 := by rintro rfl; simp at hed; exact hk.2 hed.symm
    have habs : |k| ≤ ⌊K⌋ := abs_le.mpr hk.1
    have hnat : (e.natAbs : ℤ) ^ 2 = e ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    have hepos : 1 ≤ e.natAbs := Int.natAbs_pos.mpr he0
    have hdk : |d| ≤ |k| := by
      rw [← hed, abs_mul]
      have : 1 ≤ |e ^ 2| := by rw [abs_pow]; exact one_le_pow₀ (Int.one_le_abs he0)
      nlinarith [abs_nonneg d]
    have hek : (e.natAbs : ℤ) ≤ |k| := by
      rw [← hed, abs_mul, ← hnat]
      have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
      have : (e.natAbs : ℤ) ≤ (e.natAbs : ℤ) ^ 2 := by nlinarith
      calc (e.natAbs : ℤ) ≤ (e.natAbs : ℤ) ^ 2 := this
        _ = |(e.natAbs : ℤ) ^ 2| := by rw [abs_of_nonneg (by positivity)]
        _ ≤ |(e.natAbs : ℤ) ^ 2| * |d| := by nlinarith [abs_nonneg ((e.natAbs : ℤ) ^ 2)]
    refine ⟨(d, e.natAbs - 1), ?_, hne ∘ ?_, ?_⟩
    · simp only [Finset.mem_product, squarefreeFrequencies, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range]
      refine ⟨⟨abs_le.mp (hdk.trans habs), hd0, hd⟩, ?_⟩
      have : (e.natAbs : ℤ) ≤ ⌊K⌋ := hek.trans habs
      have h' : e.natAbs ≤ ⌊K⌋₊ := by
        have : (e.natAbs : ℝ) ≤ K := by
          have h6 := (Int.le_floor.mp this); rwa [Int.cast_natCast] at h6
        exact Nat.le_floor this
      omega
    · intro h0
      rw [← h0]
      simp only
      rw [Nat.sub_add_cancel hepos, hnat, mul_comm, hed]
    · simp only
      rw [Nat.sub_add_cancel hepos, hnat, mul_comm, hed]
  · intro kn _ _
    rfl

/-- `ℱ₂(F_Li)` is even and vanishes for `|y| > 1/16`. -/
private lemma liMajorantFourier_neg (y : ℝ) : liMajorantFourier
    (-y) = liMajorantFourier y := by
  obtain ⟨heven, -, -, -, -⟩ := liMajorant_spec
  unfold liMajorantFourier arithmeticFourier
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [heven x]
  push_cast
  ring_nf

private lemma liMajorantFourier_eq_zero {y : ℝ}
    (hy : 1 / 16 < |y|) : liMajorantFourier y = 0 := by
  obtain ⟨-, -, -, -, hvan⟩ := liMajorant_spec
  exact hvan y hy

/-- `r₁^{-1/2-it} n₁^{-1-it} r₂^{-1/2+it} n₂^{-1+it} = m₁^{-1/2-it} m₂^{-1/2+it} / √(n₁n₂)`. -/
private lemma separated_mPowers_eq {r1 n1 r2 n2 : ℕ} (h1 : 0 < r1) (h2 : 0 < n1) (h3 : 0 < r2)
    (h4 : 0 < n2)
    (t : ℝ) :
    (r1 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (n1 : ℂ) ^ (-1 - (t : ℂ) * Complex.I) *
      (r2 : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (n2 : ℂ) ^ (-1 + (t : ℂ) * Complex.I) =
    ((r1 * n1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
      ((r2 * n2 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
      (((Real.sqrt n1 : ℝ) : ℂ) * ((Real.sqrt n2 : ℝ) : ℂ)) := by
  have hs : ∀ {n : ℕ}, 0 < n → ((Real.sqrt n : ℝ) : ℂ) = Complex.exp
      ((Real.log n : ℂ) * (1 / 2)) := by
    intro n hn
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _),
        ofReal_cpow_eq_exp_log_mul (by exact_mod_cast hn)]
    push_cast; ring_nf
  rw [hs h2, hs h4, natCast_cpow_eq_exp h1, natCast_cpow_eq_exp h2,
      natCast_cpow_eq_exp h3, natCast_cpow_eq_exp h4,
    natCast_cpow_eq_exp (Nat.mul_pos h1 h2),
        natCast_cpow_eq_exp (Nat.mul_pos h3 h4)]
  simp only [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-! ### Assembly -/

private lemma sum_comm_five {M : Type*} [AddCommMonoid M] {α β γ δ ε : Type*} (A : Finset α)
    (B : Finset β) (C : Finset γ) (D : Finset δ) (E : Finset ε) (f : α → β → γ → δ → ε → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e =
      ∑ e ∈ E, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ e ∈ E, ∑ c ∈ C, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ e ∈ E, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The coefficient of `ℱ₂(F_Li)` after the dyadic and four-copy sums are removed. -/
private noncomputable def separatedRegroupedCoeff (g h : HolomorphicNewform) (N t : ℝ)
    (q : SeparatedIndex) (n : ℕ) : ℂ :=
  gaussResidualCoeff g h q.1 q.2.1 q.2.2.1 (n + 1) * liPolynomialCoeff g h
      (frequencyDiscriminant q.1) q.2.2.2.1 *
    liPolynomialCoeff g h (frequencyDiscriminant q.1) q.2.2.2.2 *
    (liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) : ℂ) * (liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) : ℂ) *
    separatedPowers t q

private lemma twistedHeckeCoeff_eq_liPolynomialCoeff_div (g h : HolomorphicNewform) (Δ : ℤ)
    (n : ℕ) :
    twistedHeckeCoeff g h Δ n = liPolynomialCoeff g h Δ n / ((Real.sqrt n : ℝ) : ℂ) := by
  unfold twistedHeckeCoeff liPolynomialCoeff; split_ifs <;> simp

private lemma liMajorantFourier_abs
    (y : ℝ) : liMajorantFourier |y| = liMajorantFourier y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, liMajorantFourier_neg]

/-- The `(k₁, n, m₁, m₂)` summand after regrouping. -/
private noncomputable def separatedSummand (g h : HolomorphicNewform) (X N t : ℝ) (k1 : ℤ)
    (n m1 m2 : ℕ) : ℂ :=
  (if Nat.Coprime (m1 * m2) (badProduct g) then heckeGaussPairCoeff h
      (k1 * ((n + 1 : ℕ) : ℤ) ^ 2) m1 m2 else 0) *
    (liCutoff ((m1 : ℝ) / N) : ℂ) * (liCutoff ((m2 : ℝ) / N) : ℂ) *
    (m1 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (m2 : ℂ) ^
        (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
    liMajorantFourier (X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m1 : ℝ) * m2))

private lemma sum_divisorsAntidiagonal_separatedRegroupedCoeff
    (g h : HolomorphicNewform) (X N t : ℝ) (k1 : ℤ) (n : ℕ)
    {m1 m2 : ℕ} (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) :
    ∑ x ∈ m1.divisorsAntidiagonal, ∑ y ∈ m2.divisorsAntidiagonal,
      separatedRegroupedCoeff g h N t (k1, x.2, y.2, x.1, y.1) n * liMajorantFourier
          (separatedArgument X (k1, x.2, y.2, x.1, y.1) n) =
      separatedSummand g h X N t k1 n m1 m2 := by
  set D : ℂ := (liCutoff ((m1 : ℝ) / N) : ℂ) * (liCutoff ((m2 : ℝ) / N) : ℂ) *
    (m1 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (m2 : ℂ) ^
        (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
    liMajorantFourier (X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m1 : ℝ) * m2)) with hD
  have hterm : ∀ x ∈ m1.divisorsAntidiagonal, ∀ y ∈ m2.divisorsAntidiagonal,
      separatedRegroupedCoeff g h N t (k1, x.2, y.2, x.1, y.1) n * liMajorantFourier
          (separatedArgument X (k1, x.2, y.2, x.1, y.1) n) =
      gaussResidualCoeff g h k1 x.2 y.2 (n + 1) * twistedHeckeCoeff g h
          (frequencyDiscriminant k1) x.1 *
        twistedHeckeCoeff g h (frequencyDiscriminant k1) y.1 * D := by
    intro x hx y hy
    obtain ⟨hxe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨hye, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy
    have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hxe; exact hm1 hxe.symm
    have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hxe; exact hm1 hxe.symm
    have h3 : y.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hye; exact hm2 hye.symm
    have h4 : y.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hye; exact hm2 hye.symm
    have hE := separated_mPowers_eq (r1 := x.2) (n1 := x.1) (r2 := y.2) (n2 := y.1)
        (Nat.pos_of_ne_zero h2)
      (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h4) (Nat.pos_of_ne_zero h3) t
    have hm1' : x.2 * x.1 = m1 := by rw [mul_comm]; exact hxe
    have hm2' : y.2 * y.1 = m2 := by rw [mul_comm]; exact hye
    rw [hm1', hm2'] at hE
    have hc1 : (x.2 : ℝ) * x.1 = m1 := by exact_mod_cast hm1'
    have hc2 : (y.2 : ℝ) * y.1 = m2 := by exact_mod_cast hm2'
    have hX : separatedArgument X (k1, x.2, y.2, x.1, y.1) n = X * |(k1 : ℝ)| *
        ((n + 1 : ℕ) : ℝ) ^ 2 /
        ((m1 : ℝ) * m2) := by
      unfold separatedArgument; simp only; rw [← hc1, ← hc2]; ring_nf
    simp only [separatedRegroupedCoeff, separatedPowers] at ⊢
    rw [hE, hX, hc1, hc2, twistedHeckeCoeff_eq_liPolynomialCoeff_div,
        twistedHeckeCoeff_eq_liPolynomialCoeff_div, hD]
    have hs1 : ((Real.sqrt x.1 : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt x.1 := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h1)
      exact_mod_cast this.ne'
    have hs2 : ((Real.sqrt y.1 : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt y.1 := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h3)
      exact_mod_cast this.ne'
    field_simp
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
  simp_rw [← Finset.sum_mul]
  rw [sum_gaussResidualCoeff_mul_twistedHeckeCoeff g h k1 (Nat.succ_ne_zero n) hm1 hm2]
  unfold separatedSummand
  rw [hD]
  ring

private lemma le_floor_of_separatedRegroupedCoeff_ne_zero (g h : HolomorphicNewform) {N : ℝ}
    (hN : 0 < N) (t : ℝ) {q : SeparatedIndex}
    {n : ℕ} (hne : separatedRegroupedCoeff g h N t q n ≠ 0) :
    q.2.1 * q.2.2.2.1 ≤ ⌊2 * N⌋₊ ∧ q.2.2.1 * q.2.2.2.2 ≤ ⌊2 * N⌋₊ := by
  have hG1 : liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) ≠ 0 := by
    intro h0; apply hne; unfold separatedRegroupedCoeff; rw [h0]; simp
  have hG2 : liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) ≠ 0 := by
    intro h0; apply hne; unfold separatedRegroupedCoeff; rw [h0]; simp
  have e1 := (mem_Ioo_of_liCutoff_ne_zero hG1).2
  have e2 := (mem_Ioo_of_liCutoff_ne_zero hG2).2
  rw [div_lt_iff₀ hN] at e1 e2
  constructor
  · apply Nat.le_floor; push_cast; linarith
  · apply Nat.le_floor; push_cast; linarith

private lemma sum_Icc_separatedRegroupedCoeff (g h : HolomorphicNewform)
    (X : ℝ) {N : ℝ} (hN : 0 < N)
    (t : ℝ) (k1 : ℤ) (n : ℕ) (B : ℕ) (hB : ⌊2 * N⌋₊ ≤ B) :
    ∑ r1 ∈ Finset.Icc 1 B, ∑ r2 ∈ Finset.Icc 1 B, ∑ n1 ∈ Finset.Icc 1 B, ∑ n2 ∈ Finset.Icc 1 B,
      separatedRegroupedCoeff g h N t (k1, r1, r2, n1, n2) n * liMajorantFourier
          (separatedArgument X (k1, r1, r2, n1, n2) n) =
    ∑ m1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        separatedSummand g h X N t k1 n m1 m2 := by
  set φ : ℕ → ℕ → ℕ → ℕ → ℂ := fun r1 r2 n1 n2 =>
    separatedRegroupedCoeff g h N t (k1, r1, r2, n1, n2) n * liMajorantFourier
        (separatedArgument X (k1, r1, r2, n1, n2) n) with hφ
  have hswap : ∑ r1 ∈ Finset.Icc 1 B, ∑ r2 ∈ Finset.Icc 1 B, ∑ n1 ∈ Finset.Icc 1 B,
      ∑ n2 ∈ Finset.Icc 1 B, φ r1 r2 n1 n2 =
      ∑ r1 ∈ Finset.Icc 1 B, ∑ n1 ∈ Finset.Icc 1 B, ∑ r2 ∈ Finset.Icc 1 B,
      ∑ n2 ∈ Finset.Icc 1 B, φ r1 r2 n1 n2 :=
    Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
  have hvan : ∀ r1 r2 n1 n2, φ r1 r2 n1 n2 ≠ 0 →
      r1 * n1 ≤ ⌊2 * N⌋₊ ∧ r2 * n2 ≤ ⌊2 * N⌋₊ := by
    intro r1 r2 n1 n2 hne
    have : separatedRegroupedCoeff g h N t (k1, r1, r2, n1, n2) n ≠ 0 := by
      intro h0; apply hne; simp only [hφ, h0, zero_mul]
    exact le_floor_of_separatedRegroupedCoeff_ne_zero g h hN t this
  rw [hswap]
  have hin : ∀ r1 n1, ∑ r2 ∈ Finset.Icc 1 B, ∑ n2 ∈ Finset.Icc 1 B, φ r1 r2 n1 n2 =
      ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ y ∈ m2.divisorsAntidiagonal, φ r1 y.2 n1 y.1 :=
    fun r1 n1 => sum_Icc_sum_Icc_eq_sum_divisorsAntidiagonal (fun r2 n2 => φ r1 r2 n1 n2) B _ hB
      (fun r2 n2 _ _ hne => (hvan r1 r2 n1 n2 hne).2)
  simp_rw [hin]
  rw [sum_Icc_sum_Icc_eq_sum_divisorsAntidiagonal (fun r1 n1 => ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      ∑ y ∈ m2.divisorsAntidiagonal,
    φ r1 y.2 n1 y.1) B _ hB]
  · refine Finset.sum_congr rfl fun m1 hm1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m2 hm2 => ?_
    simp only [Finset.mem_Icc] at hm1 hm2
    exact sum_divisorsAntidiagonal_separatedRegroupedCoeff g h X N t k1 n (by omega) (by omega)
  · intro r1 n1 _ _ hne
    obtain ⟨m2, -, hm2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm2
    exact (hvan r1 y.2 n1 y.1 hy).1

open Classical in
private lemma liNonzeroTerm_eq_sum_separatedSummand
    (g h : HolomorphicNewform) {X N : ℝ} (hX : 0 < X)
    (hN : 0 < N) (t : ℝ) :
    liNonzeroTerm g h X N t = ∑ m1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      ∑ k1 ∈ squarefreeFrequencies (liFrequencyCap X N), ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊,
        separatedSummand g h X N t k1 n m1 m2 := by
  have hK : 0 ≤ liFrequencyCap X N := by
    unfold liFrequencyCap; positivity
  unfold liNonzeroTerm
  refine Finset.sum_congr rfl fun m1 hm1 => Finset.sum_congr rfl fun m2 hm2 => ?_
  simp only [Finset.mem_Icc] at hm1 hm2
  have hm : (0 : ℝ) < ((m1 * m2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hm4 : ((m1 * m2 : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
    have h1 : (m1 : ℝ) ≤ 2 * N := by
      have := Nat.floor_le (show 0 ≤ 2 * N by linarith); have : (m1 : ℝ) ≤ ⌊2 * N⌋₊ := by
        exact_mod_cast hm1.2
      linarith
    have h2 : (m2 : ℝ) ≤ 2 * N := by
      have := Nat.floor_le (show 0 ≤ 2 * N by linarith); have : (m2 : ℝ) ≤ ⌊2 * N⌋₊ := by
        exact_mod_cast hm2.2
      linarith
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m1, Nat.cast_nonneg (α := ℝ) m2]
  by_cases hcop : Nat.Coprime (m1 * m2) (badProduct g)
  · rw [ite_eq_left hcop]
    set f : ℤ → ℂ := fun k => quadraticGauss k (m1 * m2) / ((m1 * m2 : ℕ) : ℂ) *
      liMajorantFourier ((k : ℝ) * X / ((m1 * m2 : ℕ) : ℝ)) with hf
    have hvan : ∀ k : ℤ, liFrequencyCap X N < |(k : ℝ)| → f k = 0 := by
      intro k hk
      simp only [hf]
      rw [liMajorantFourier_eq_zero, mul_zero]
      rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hm, lt_div_iff₀ hm]
      unfold liFrequencyCap at hk
      have : N ^ 2 / (4 * X) * X = N ^ 2 / 4 := by field_simp
      nlinarith
    have hts := tsum_ne_zero_eq_sum_squarefree_mul_sq f hvan
    simp only [hf] at hts
    unfold liMajorantFourier at hts
    rw [hts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hk0 : k1 ≠ 0 := (Finset.mem_filter.mp hk1).2.1
    have hab : |((k1 * ((n + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) * X / ((m1 * m2 : ℕ) : ℝ)| =
        X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m1 : ℝ) * m2) := by
      rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hm]
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]
      ring
    have hF : arithmeticFourier (fun x => (liMajorant x : ℂ))
        (((k1 * ((n + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) * X / ((m1 * m2 : ℕ) : ℝ)) =
        liMajorantFourier (X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m1 : ℝ) * m2)) := by
      rw [← hab, liMajorantFourier_abs]; rfl
    rw [hF]
    unfold separatedSummand liPairCoefficient heckeGaussPairCoeff
    rw [ite_eq_left hcop]
    have hm1c : (m1 : ℂ) ≠ 0 := by exact_mod_cast (show m1 ≠ 0 by omega)
    have hm2c : (m2 : ℂ) ≠ 0 := by exact_mod_cast (show m2 ≠ 0 by omega)
    rw [show -(1 / 2 : ℂ) - (t : ℂ) * Complex.I = -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) by ring,
      show -(1 / 2 : ℂ) + (t : ℂ) * Complex.I = -((1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring,
      Complex.cpow_neg, Complex.cpow_neg]
    have h1 : (m1 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    have h2 : (m2 : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    push_cast
    field_simp
  · rw [ite_eq_right hcop]
    symm
    refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun n _ => ?_
    simp [separatedSummand, hcop]

private lemma separatedCoefficient_mul_liMajorantFourier_eq_zero
    (g h : HolomorphicNewform) {X N : ℝ} (hX : 0 < X)
    (hN : 0 < N) (t R1 R2 L1 L2 : ℝ) {S : Finset ℤ} (hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k) {B : ℕ}
    {q : SeparatedIndex} (hq : q ∈ separatedIndexSet S B) {n : ℕ} (hn : ⌊liFrequencyCap X N⌋₊ ≤ n) :
    separatedCoefficient g h N t R1 R2 L1 L2 q n * liMajorantFourier
        (separatedArgument X q n) = 0 := by
  obtain ⟨hk, h1, h2, h3, h4⟩ := of_mem_separatedIndexSet hq
  by_cases hG1 : liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) = 0
  · unfold separatedCoefficient; rw [hG1]; simp
  by_cases hG2 : liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) = 0
  · unfold separatedCoefficient; rw [hG2]; simp
  have e1 := (mem_Ioo_of_liCutoff_ne_zero hG1).2
  have e2 := (mem_Ioo_of_liCutoff_ne_zero hG2).2
  rw [div_lt_iff₀ hN] at e1 e2
  have hk1 : (1 : ℝ) ≤ |(q.1 : ℝ)| := by
    have := Int.one_le_abs (hS _ hk).1; exact_mod_cast this
  have hnK : liFrequencyCap X N < (n : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (liFrequencyCap X N)
    have : (⌊liFrequencyCap X N⌋₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp1 : (0 : ℝ) < (q.2.1 : ℝ) * q.2.2.2.1 := by
    have : (0 : ℝ) < q.2.1 := by exact_mod_cast h1
    have : (0 : ℝ) < q.2.2.2.1 := by exact_mod_cast h3
    positivity
  have hp2 : (0 : ℝ) < (q.2.2.1 : ℝ) * q.2.2.2.2 := by
    have : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h2
    have : (0 : ℝ) < q.2.2.2.2 := by exact_mod_cast h4
    positivity
  have hP : (q.2.1 : ℝ) * q.2.2.2.1 * q.2.2.1 * q.2.2.2.2 < 4 * N ^ 2 := by
    have : (q.2.1 : ℝ) * q.2.2.2.1 * q.2.2.1 * q.2.2.2.2 =
        ((q.2.1 : ℝ) * q.2.2.2.1) * ((q.2.2.1 : ℝ) * q.2.2.2.2) := by ring
    rw [this]; nlinarith
  rw [liMajorantFourier_eq_zero, mul_zero]
  have hx := separatedArgument_pos hX hS hq n
  rw [abs_of_pos hx]
  unfold separatedArgument
  rw [lt_div_iff₀ (by positivity)]
  unfold liFrequencyCap at hnK
  have hsq : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith
  have : N ^ 2 / (4 * X) * X = N ^ 2 / 4 := by field_simp
  have hXK : N ^ 2 / 4 < X * ((n : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hnK hX
    linarith [this]
  have a1 : X * ((n : ℝ) + 1) ≤ X * |(q.1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have : (n : ℝ) + 1 ≤ |(q.1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma sum_sum_sum_sum_const_mul_mul {α β : Type*} (J : Finset α) (L : Finset β) (C : ℂ)
    (a b : α → β → ℂ) :
    ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ ℓ₁ ∈ L, ∑ ℓ₂ ∈ L, C * a j₁ ℓ₁ * b j₂ ℓ₂ =
      C * (∑ j₁ ∈ J, ∑ ℓ₁ ∈ L, a j₁ ℓ₁) * (∑ j₂ ∈ J, ∑ ℓ₂ ∈ L, b j₂ ℓ₂) := by
  rw [Finset.mul_sum J (fun j₁ => ∑ ℓ₁ ∈ L, a j₁ ℓ₁) C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum L (fun ℓ₁ => a j₁ ℓ₁) C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [Finset.mul_sum]

private lemma sum_dyadic_separatedCoefficient (g h : HolomorphicNewform) {N : ℝ} (hN : 1 ≤ N)
    (t : ℝ) {S : Finset ℤ}
    {B : ℕ} {q : SeparatedIndex} (hq : q ∈ separatedIndexSet S B) (n : ℕ) :
    ∑ j₁ ∈ dyadicExponents N, ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ),
      ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
        separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
            (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
          (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) q n = separatedRegroupedCoeff g h N t q n := by
  obtain ⟨-, h1, h2, h3, h4⟩ := of_mem_separatedIndexSet hq
  set c : ℂ := gaussResidualCoeff g h q.1 q.2.1 q.2.2.1 (n + 1) *
    liPolynomialCoeff g h (frequencyDiscriminant q.1) q.2.2.2.1 * liPolynomialCoeff g h
        (frequencyDiscriminant q.1) q.2.2.2.2 *
    separatedPowers t q with hc
  set a : ℕ → ℤ → ℂ := fun j ℓ => (liCutoff ((q.2.1 : ℝ) / (2 : ℝ) ^ j) : ℂ) *
    (liCutoff ((q.2.2.2.1 : ℝ) / liSeparatedLength N ((2 : ℝ) ^ j) ℓ) : ℂ) with ha
  set b : ℕ → ℤ → ℂ := fun j ℓ => (liCutoff ((q.2.2.1 : ℝ) / (2 : ℝ) ^ j) : ℂ) *
    (liCutoff ((q.2.2.2.2 : ℝ) / liSeparatedLength N ((2 : ℝ) ^ j) ℓ) : ℂ) with hb
  set G1 : ℂ := (liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) : ℂ)
  set G2 : ℂ := (liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) : ℂ)
  have hterm : ∀ j₁ j₂ : ℕ, ∀ ℓ₁ ℓ₂ : ℤ,
      separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
          (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
        (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) q n = (c * G1 * G2) * a j₁ ℓ₁ * b j₂ ℓ₂ := by
    intro j₁ j₂ ℓ₁ ℓ₂
    simp only [separatedCoefficient, separatedCutoffWeight, ha, hb, hc]
    ring
  simp_rw [hterm]
  have hfac : ∑ j₁ ∈ dyadicExponents N, ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ),
      ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ), (c * G1 * G2) * a j₁ ℓ₁ * b j₂ ℓ₂ =
      c * (G1 * ∑ j₁ ∈ dyadicExponents N, ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), a j₁ ℓ₁) *
        (G2 * ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ), b j₂ ℓ₂) := by
    rw [sum_sum_sum_sum_const_mul_mul]; ring
  rw [hfac]
  have hp1 := liCutoff_mul_sum_dyadic_partition hN (r := q.2.1) (n := q.2.2.2.1) h1 h3
  have hp2 := liCutoff_mul_sum_dyadic_partition hN (r := q.2.2.1) (n := q.2.2.2.2) h2 h4
  have hc1 : G1 * ∑ j₁ ∈ dyadicExponents N, ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), a j₁ ℓ₁ = G1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hp1
    simp only [Complex.ofReal_mul, Complex.ofReal_sum] at this
    exact this
  have hc2 : G2 * ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ), b j₂ ℓ₂ = G2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hp2
    simp only [Complex.ofReal_mul, Complex.ofReal_sum] at this
    exact this
  rw [hc1, hc2]
  simp only [separatedRegroupedCoeff, hc]
  ring

open Classical in
private lemma sum_separatedRegroupedCoeff_eq_liNonzeroTerm
    (g h : HolomorphicNewform) {X N : ℝ} (hX : 0 < X) (hN : 0 < N) (t : ℝ) (B : ℕ)
    (hB : ⌊2 * N⌋₊ ≤ B) :
    ∑ q ∈ separatedIndexSet (squarefreeFrequencies (liFrequencyCap X N)) B,
        ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊,
      separatedRegroupedCoeff g h N t q n * liMajorantFourier
          (separatedArgument X q n) = liNonzeroTerm g h X N t := by
  rw [liNonzeroTerm_eq_sum_separatedSummand g h hX hN t]
  simp only [separatedIndexSet, Finset.sum_product]
  have hk : ∀ k1 : ℤ, ∑ r1 ∈ Finset.Icc 1 B, ∑ r2 ∈ Finset.Icc 1 B, ∑ n1 ∈ Finset.Icc 1 B,
      ∑ n2 ∈ Finset.Icc 1 B, ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊,
        separatedRegroupedCoeff g h N t (k1, r1, r2, n1, n2) n * liMajorantFourier
            (separatedArgument X (k1, r1, r2, n1, n2) n) =
      ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊, ∑ m1 ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊, separatedSummand g h X N t k1 n m1 m2 := by
    intro k1
    rw [sum_comm_five]
    exact Finset.sum_congr rfl fun n _ => sum_Icc_separatedRegroupedCoeff g h X hN t k1 n B hB
  simp_rw [hk]
  calc _ = ∑ k1 ∈ squarefreeFrequencies (liFrequencyCap X N), ∑ m1 ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊,
          separatedSummand g h X N t k1 n m1 m2 := by
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
    _ = ∑ m1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ k1 ∈ squarefreeFrequencies (liFrequencyCap X N),
        ∑ m2 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n ∈ Finset.range ⌊liFrequencyCap X N⌋₊,
          separatedSummand g h X N t k1 n m1 m2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m1 _ => Finset.sum_comm

open Classical in
/-- Exact separated Poisson–Mellin identity: for `X, N ≥ 1`, real `t` and `h ∈ ℋ_g`,
`𝒯_h(X,N,t)` equals the sum over dyadic `R₁, R₂ ∈ {2^j : j ≥ 0}` with `R₁, R₂ ≤ 4N` and over
`ℓ₁, ℓ₂ ∈ {-1,0,1,2}` of the triple integral
`∫_{(3/5)} ∫_{(-1/2)} ∫_{(-1/2)} A_F(s) X^{-s} N^{u+v+2s} 𝔐G(u+s) 𝔐G(v+s)
  · ∑*_{0<|k₁|≤K(X,N)} |k₁|^{-s} ℛ_h(k₁;R₁,R₂,t,Im u,Im v;s)
  · P_h(Δ(k₁); N_{ℓ₁}(N,R₁), t+Im u) P_h(Δ(k₁); N_{ℓ₂}(N,R₂), -t+Im v)  dv du ds/(2πi)³`,
where `∑*` runs over signed squarefree `k₁` and each `∫_{(α)} · dz/(2πi)` is `verticalIntegral α`
(innermost integral in `v`, then `u`, then `s`). -/
theorem liNonzeroTerm_eq_separated (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {h : HolomorphicNewform} (hh : h ∈ fixedTwistOrbit g) {X N : ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N)
    (t : ℝ) :
    liNonzeroTerm g h X N t =
      ∑ j₁ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
      ∑ j₂ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
      ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
        verticalIntegral (3 / 5) fun s =>
        verticalIntegral (-1 / 2) fun u =>
        verticalIntegral (-1 / 2) fun v =>
          liCosineMellinKernel s * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) *
            mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) *
            mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
            ∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                (fun k : ℤ => k ≠ 0 ∧ Squarefree k),
              ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
                gaussResidualSmoothing g h k₁ ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u.im v.im s *
                liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + u.im) *
                liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + v.im) := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  set K := liFrequencyCap X N with hKdef
  set S := squarefreeFrequencies K with hSdef
  set B := ⌊8 * N⌋₊ with hBdef
  set M := ⌊K⌋₊ with hMdef
  set Lset : Finset ℤ := {-1, 0, 1, 2} with hLset
  have hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  have hB2N : ⌊2 * N⌋₊ ≤ B := Nat.floor_le_floor (by linarith)
  have hBR : ∀ j ∈ dyadicExponents N, 2 * (2 : ℝ) ^ j ≤ B := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 8 * N := by push_cast; rw [pow_succ]; linarith
    have := Nat.le_floor this
    have : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
    push_cast at this; rw [pow_succ] at this; linarith
  have hLpos : ∀ j : ℕ, ∀ ℓ : ℤ, 0 < liSeparatedLength N ((2 : ℝ) ^ j) ℓ := by
    intro j ℓ; unfold liSeparatedLength; positivity
  have hBL : ∀ j : ℕ, ∀ ℓ ∈ Lset, 2 * liSeparatedLength N ((2 : ℝ) ^ j) ℓ ≤ B := by
    intro j ℓ hℓ
    have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
      simp only [hLset, Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl | rfl <;> norm_num
    have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hL : liSeparatedLength N ((2 : ℝ) ^ j) ℓ ≤ 2 * N := by
      unfold liSeparatedLength
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) * (2 : ℝ) ^ j := by nlinarith
      nlinarith
    have hfl : 8 * N - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    linarith
  symm
  calc _ = ∑ j₁ ∈ dyadicExponents N, ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset,
        ∑ q ∈ separatedIndexSet S B, ∑ n ∈ Finset.range M,
          separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
              (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
            (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) q n * liMajorantFourier
                (separatedArgument X q n) := by
        refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ =>
          Finset.sum_congr rfl fun ℓ₁ hℓ₁ => Finset.sum_congr rfl fun ℓ₂ hℓ₂ => ?_
        rw [show ((Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => k ≠ 0 ∧ Squarefree k)) = S from rfl]
        rw [separated_tripleIntegral_eq hRP g h hh hX0 hN0 t (one_le_pow₀ (by norm_num))
            (one_le_pow₀ (by norm_num))
          (hLpos j₁ ℓ₁) (hLpos j₂ ℓ₂) B (hBR j₁ hj₁) (hBR j₂ hj₂) (hBL j₁ ℓ₁ hℓ₁)
          (hBL j₂ ℓ₂ hℓ₂) S hS]
        refine Finset.sum_congr rfl fun q hq => ?_
        refine tsum_eq_sum (L := SummationFilter.unconditional ℕ) fun n hn => ?_
        exact separatedCoefficient_mul_liMajorantFourier_eq_zero g h hX0 hN0 t _ _ _ _ hS hq
            (by simpa using hn)
    _ = ∑ p ∈ separatedIndexSet S B ×ˢ Finset.range M, ∑ j₁ ∈ dyadicExponents N,
        ∑ j₂ ∈ dyadicExponents N, ∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset,
          separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
              (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
            (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) p.1 p.2 * liMajorantFourier
                (separatedArgument X p.1 p.2) := by
        rw [← sum_comm_five (dyadicExponents N) (dyadicExponents N) Lset Lset
            (separatedIndexSet S B ×ˢ Finset.range M)
          (fun j₁ j₂ ℓ₁ ℓ₂ p => separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
            (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
                (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) p.1 p.2 *
              liMajorantFourier (separatedArgument X p.1 p.2))]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
        exact (Finset.sum_product' (f := fun q n =>
          separatedCoefficient g h N t ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂)
              (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁)
            (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) q n * liMajorantFourier
                (separatedArgument X q n)) _ _).symm
    _ = ∑ p ∈ separatedIndexSet S B ×ˢ Finset.range M,
        separatedRegroupedCoeff g h N t p.1 p.2 * liMajorantFourier
        (separatedArgument X p.1 p.2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [← Finset.sum_mul]
        rw [sum_dyadic_separatedCoefficient g h hN t (Finset.mem_product.mp hp).1 p.2]
    _ = _ := by
        rw [Finset.sum_product' (f := fun q n => separatedRegroupedCoeff g h N t q n *
            liMajorantFourier (separatedArgument X q n))]
        exact sum_separatedRegroupedCoeff_eq_liNonzeroTerm g h hX0 hN0 t B hB2N

end AnalyticRankExpDecay

end
