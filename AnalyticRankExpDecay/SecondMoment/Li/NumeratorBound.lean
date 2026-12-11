module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

public import AnalyticRankExpDecay.SecondMoment.Li.NumeratorFactor

import AnalyticRankExpDecay.Analysis.Complex.InfiniteProduct
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorLocal
import Mathlib.Tactic.Lemma

/-!
# Convergence and the bound of Li's regular numerator

Li, Lemma 2.5 (last paragraph): for `h ∈ ℋ_g`, `0 < η < 1/3`, signed squarefree `k₁ ≠ 0` and
`a ≥ 1`, the Euler product `Z_{2,h}(α, β, γ; k₁, a) = ∏_p Z_{2,h,p}` converges absolutely and
locally uniformly on the closed half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η`, and
`|Z_{2,h}(α, β, γ; k₁, a)| ≪_{h,η,ϑ} a^ϑ` there, uniformly in `k₁`, `a` and the imaginary parts.

Both follow from the local estimate `‖Z_{2,h,p} - 1‖ ≤ fullMajorant g η a p`
(`LiNumerator.norm_sub_one_le_fullMajorant`), a summable majorant independent of `(α, β, γ)`.
Uniform convergence is `LiNumerator.hasProdUniformlyOn_of_norm_sub_one_le`. For the bound,
`‖∏' Z_{2,h,p}‖ ≤ exp (∑' ‖Z_{2,h,p} - 1‖)`, the sum is at most the sum of the good majorant
plus `(3·10¹¹ + 1)(|S_g| + ω(a))`, and `exp (K ω(a)) ≪_{K,ϑ} a^ϑ`.

## Main results

* `RamanujanPetersson.summable_norm_gaussRegularLocalFactor_sub_one`,
  `RamanujanPetersson.hasProdLocallyUniformlyOn_gaussRegularLocalFactor`: the Euler product
  converges absolutely and locally uniformly.
* `RamanujanPetersson.exists_norm_gaussRegularNumerator_le`: `|Z_{2,h}(α, β, γ; k₁, a)| ≪ a^ϑ`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.5.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open LiNumerator

/-- `exp (K ω(a)) ≤ C a^ϑ`. -/
private lemma exp_card_primeFactors_le {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ, 1 ≤ a →
      Real.exp (K * (a.primeFactors.card : ℝ)) ≤ C * (a : ℝ) ^ θ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (K / θ))
  refine ⟨Real.exp (K * N), (Real.exp_pos _).le, fun a ha => ?_⟩
  set P := a.primeFactors
  have e1 : Real.exp (K * (P.card : ℝ)) = ∏ _p ∈ P, Real.exp K := by
    rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [e1, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p < N)]
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp hK
  -- small primes
  have hsmall : ∏ _p ∈ P.filter (fun p => p < N), Real.exp K ≤ Real.exp (K * N) := by
    rw [Finset.prod_const]
    have hc : (P.filter (fun p => p < N)).card ≤ N := by
      calc (P.filter (fun p => p < N)).card ≤ (Finset.range N).card :=
            Finset.card_le_card (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)
        _ = N := Finset.card_range N
    calc Real.exp K ^ (P.filter (fun p => p < N)).card ≤ Real.exp K ^ N :=
          pow_le_pow_right₀ hK1 hc
      _ = Real.exp (K * N) := by rw [← Real.exp_nat_mul, mul_comm]
  -- large primes
  have hlarge : ∏ _p ∈ P.filter (fun p => ¬ p < N), Real.exp K ≤ (a : ℝ) ^ θ := by
    calc ∏ _p ∈ P.filter (fun p => ¬ p < N), Real.exp K
        ≤ ∏ p ∈ P.filter (fun p => ¬ p < N), (p : ℝ) ^ θ := by
          refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
          have hpN : (N : ℝ) ≤ p := by
            exact_mod_cast not_lt.1 (Finset.mem_filter.1 hp).2
          have h1 : Real.exp (K / θ) ≤ p := hN.trans hpN
          calc Real.exp K = Real.exp (K / θ) ^ θ := by
                rw [← Real.exp_mul, div_mul_cancel₀ _ hθ.ne']
            _ ≤ (p : ℝ) ^ θ := Real.rpow_le_rpow (Real.exp_pos _).le h1 hθ.le
      _ = (∏ p ∈ P.filter (fun p => ¬ p < N), (p : ℝ)) ^ θ :=
          Real.finsetProd_rpow _ (fun p : ℕ => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) θ
      _ ≤ (a : ℝ) ^ θ := by
          refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) ?_ hθ.le
          have hd : ∏ p ∈ P.filter (fun p => ¬ p < N), p ≤ a :=
            Nat.le_of_dvd (by omega) ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p)
              (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd a))
          rw [← Nat.cast_prod]
          exact_mod_cast hd
  calc (∏ _p ∈ P.filter (fun p => p < N), Real.exp K) *
        ∏ _p ∈ P.filter (fun p => ¬ p < N), Real.exp K
      ≤ Real.exp (K * N) * (a : ℝ) ^ θ :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          (Real.exp_pos _).le

/-- **The bound for Li's regular numerator** (Li, Lemma 2.5, last paragraph, pp. 706–707): for
`h ∈ ℋ_g`, `0 < η < 1/3` and `ϑ > 0`, `|Z_{2,h}(α,β,γ;k₁,a)| ≪_{h,η,ϑ} a^ϑ` on the closed
half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η`, uniformly in signed squarefree `k₁ ≠ 0`, in
`a ≥ 1` and in all imaginary parts. -/
theorem RamanujanPetersson.exists_norm_gaussRegularNumerator_le (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1 / 3) (θ : ℝ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k1 : ℤ, Squarefree k1 → k1 ≠ 0 → ∀ a : ℕ, 1 ≤ a → ∀ x ∈ liNumeratorRegion η,
        ‖gaussRegularNumerator g h x.1 x.2.1 x.2.2 k1 a‖ ≤ C * (a : ℝ) ^ θ := by
  classical
  set M : ℝ := 300000000001
  obtain ⟨C₀, hC₀, hω⟩ := exp_card_primeFactors_le (K := M) (by norm_num) hθ
  set B : ℝ := ∑' p, goodMajorant η p
  refine ⟨Real.exp B * Real.exp (M * (badPrimes g).card) * C₀, by positivity, ?_⟩
  intro k1 hsq hk1 a ha x hx
  have hbd : ∀ p : {p : ℕ // p.Prime},
      ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ ≤ fullMajorant g η a p :=
    fun p => norm_sub_one_le_fullMajorant hRP hh hη0 hη1 hsq hk1 ha p hx
  have hu := summable_fullMajorant g hη0 hη1 a
  have hs : Summable fun p : {p : ℕ // p.Prime} =>
      ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hu
  set S : Finset ℕ := badPrimes g ∪ a.primeFactors
  set s : Finset {p : ℕ // p.Prime} := S.subtype Nat.Prime
  -- the finite part of the majorant
  have hI : ∑' p : {p : ℕ // p.Prime}, (if p.1 ∈ S then M else 0) ≤
      M * ((badPrimes g).card + a.primeFactors.card) := by
    rw [tsum_eq_sum (s := s) (fun (p : {p : ℕ // p.Prime}) hp => by
      rw [Finset.mem_subtype] at hp; rw [ite_eq_right hp])]
    have e : ∑ p ∈ s, (if p.1 ∈ S then M else 0) = ∑ _p ∈ s, M :=
      Finset.sum_congr rfl fun p hp => by rw [Finset.mem_subtype] at hp; rw [ite_eq_left hp]
    rw [e, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc : (s.card : ℝ) ≤ (badPrimes g).card + a.primeFactors.card := by
      have h1 : s.card ≤ S.card := by
        rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
      have h2 : S.card ≤ (badPrimes g).card + a.primeFactors.card := Finset.card_union_le _ _
      exact_mod_cast h1.trans h2
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have hsum : ∑' p : {p : ℕ // p.Prime},
      ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ ≤
      B + M * ((badPrimes g).card + a.primeFactors.card) := by
    calc ∑' p : {p : ℕ // p.Prime}, ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖
        ≤ ∑' p, fullMajorant g η a p := hs.tsum_le_tsum hbd hu
      _ = B + ∑' p : {p : ℕ // p.Prime}, (if p.1 ∈ S then M else 0) := by
          unfold fullMajorant
          rw [Summable.tsum_add (summable_goodMajorant hη0 hη1)]
          refine summable_of_ne_finset_zero (s := s) fun (p : {p : ℕ // p.Prime}) hp => ?_
          rw [Finset.mem_subtype] at hp; rw [ite_eq_right hp]
      _ ≤ B + M * ((badPrimes g).card + a.primeFactors.card) := by linarith
  have hnorm := norm_tprod_le_exp
    (fun p : {p : ℕ // p.Prime} => gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a) hs
  unfold gaussRegularNumerator
  calc ‖∏' p : {p : ℕ // p.Prime}, gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a‖
      ≤ Real.exp (B + M * ((badPrimes g).card + a.primeFactors.card)) :=
        hnorm.trans (Real.exp_le_exp.mpr hsum)
    _ = Real.exp B * Real.exp (M * (badPrimes g).card) *
          Real.exp (M * (a.primeFactors.card : ℝ)) := by
        rw [mul_add, Real.exp_add, Real.exp_add, mul_assoc]
    _ ≤ Real.exp B * Real.exp (M * (badPrimes g).card) * (C₀ * (a : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_left (hω a ha) (by positivity)
    _ = Real.exp B * Real.exp (M * (badPrimes g).card) * C₀ * (a : ℝ) ^ θ := by ring

private lemma norm_gaussRegularLocalFactor_sub_one_le (hRP : RamanujanPetersson)
    {g h : HolomorphicNewform} (hh : h ∈ fixedTwistOrbit g) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 3) {k1 : ℤ} (hsq : Squarefree k1) (hk1 : k1 ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    ∀ p : {p : ℕ // p.Prime}, ∀ x ∈ liNumeratorRegion η,
      ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ ≤ fullMajorant g η a p :=
  fun p _ hx => norm_sub_one_le_fullMajorant hRP hh hη0 hη1 hsq hk1 ha p hx

/-- **Absolute convergence of Li's regular numerator** (Li, Lemma 2.5, last paragraph): for
`h ∈ ℋ_g`, `0 < η < 1/3`, signed squarefree `k₁ ≠ 0` and `a ≥ 1`, `∑_p |Z_{2,h,p} - 1| < ∞` on
the closed half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η`. -/
theorem RamanujanPetersson.summable_norm_gaussRegularLocalFactor_sub_one
    (hRP : RamanujanPetersson) (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1 / 3) (k1 : ℤ) (hsq : Squarefree k1) (hk1 : k1 ≠ 0) (a : ℕ)
    (ha : 1 ≤ a) (x : ℂ × ℂ × ℂ) (hx : x ∈ liNumeratorRegion η) :
    Summable fun p : {p : ℕ // p.Prime} =>
      ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_gaussRegularLocalFactor_sub_one_le hRP hh hη0 hη1 hsq hk1 ha p x hx)
    (summable_fullMajorant g hη0 hη1 a)

/-- **Locally uniform convergence of Li's regular numerator** (Li, Lemma 2.5, last paragraph):
the Euler product `∏_p Z_{2,h,p}` converges to `Z_{2,h}(α,β,γ;k₁,a)` locally uniformly on the
closed half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η`. -/
theorem RamanujanPetersson.hasProdLocallyUniformlyOn_gaussRegularLocalFactor
    (hRP : RamanujanPetersson) (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1 / 3) (k1 : ℤ) (hsq : Squarefree k1) (hk1 : k1 ≠ 0) (a : ℕ)
    (ha : 1 ≤ a) :
    HasProdLocallyUniformlyOn
      (fun (p : {p : ℕ // p.Prime}) (x : ℂ × ℂ × ℂ) =>
        gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a)
      (fun x : ℂ × ℂ × ℂ => gaussRegularNumerator g h x.1 x.2.1 x.2.2 k1 a)
      (liNumeratorRegion η) :=
  (hasProdUniformlyOn_of_norm_sub_one_le (summable_fullMajorant g hη0 hη1 a)
    (norm_gaussRegularLocalFactor_sub_one_le hRP hh hη0 hη1 hsq hk1 ha)).hasProdLocallyUniformlyOn

end AnalyticRankExpDecay
