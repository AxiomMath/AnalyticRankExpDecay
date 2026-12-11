module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Squarefree.ProgressionCount
import AnalyticRankExpDecay.SecondMoment.DualKernelBound
import AnalyticRankExpDecay.SecondMoment.GaussEuler.Factorization
import AnalyticRankExpDecay.SecondMoment.Li.DyadicWeight
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorFactor
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Primitive.Local
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure

/-!
# The residual series of the Gauss–Euler factorization

The residual `Y_h(α, β, s; k₁, 1)` of the Gauss–Euler factorization is the Dirichlet series
`∑ C_h(k₁; r₁, r₂, r₃) r₁^{-α} r₂^{-β} r₃^{-2s}` of the regularized residual coefficients. To see
this, the Gauss–Euler series is multiplied by the Dirichlet series of the reciprocal coefficients
`μ_h` (the coefficients of `L^{(S_g)}(s, h ⊗ χ)⁻¹`) twice, and the resulting five-fold sum is
regrouped by fibres of `(a, b, n₁, n₂, k) ↦ (a n₁, b n₂, k)`. We also prove the dual
kernel bound for the dual `n`-sums of the deleted functional equation, and the strict decrease of
the frequency cap in the outer induction.

## Main results

* `exists_norm_sum_dualKernel_le`: the dual `n`-sum is bounded by dyadic integrals of
  `|P^V_{h_δ}(e; U, ·)|`.
* `reciprocalHeckeCoeff_prime_pow`: the values of `μ_h` at prime powers.
* `hasSum_gaussResidualCoeff`: the Dirichlet series of the regularized residual.
* `four_mul_liFrequencyCap_le`: `4 K(A_infl M, N) ≤ M / (A (1 + |t|)³)`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The dual kernel bound -/

/-- **Dual kernel bound.** Let `h ∈ ℋ_g`, `δ ∈ 𝒜_g` and `h_δ = (h ⊗ χ_δ)^new`. Let `e` be an odd
fundamental discriminant coprime to `P_g` with `δ e` fundamental, `E, N > 0`, `t ∈ ℝ`,
`E ≤ |e| < 2E`, `a ≥ 1` dividing `P_g²`, and `b ≥ 1` with all prime divisors in `S_g`. Then
`|∑_{n ≥ 1, (n,P_g)=1} λ_{h_δ}(n) χ_e(n) n^{-(1/2-it)} 𝒢_t(4π² b n N / (a q_{h_δ} e²))|` is at most
`C_g ∑_{U ∈ {2^j : j ≥ 0}} w(U / 𝒦(a,b,h_δ,E,N,t)) ∫_ℝ |P^V_{h_δ}(e; U, u - t)| / (1+|u|)^8 du`,
with `C_g` independent of `h, δ, e, E, N, t, a, b`. The kernel `𝒢_t` is the vertical integral at
height `c` of the dual kernel with the weight `k = k_{h_δ}`; it does not depend on the line
`c > 1`, and the bound is stated for every such `c` with `C_g` independent of `c`. -/
theorem exists_norm_sum_dualKernel_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : HolomorphicNewform), h ∈ fixedTwistOrbit g →
      ∀ (δ : ℤ), δ ∈ fixedDiscriminants g →
      ∀ (hδ : HolomorphicNewform), hδ = primitiveTwist h δ →
      ∀ (e : ℤ), IsFundamental e → Odd e → Int.gcd e (badProduct g) = 1 → IsFundamental (δ * e) →
      ∀ (E N t : ℝ), 0 < E → 0 < N → E ≤ |(e : ℝ)| → |(e : ℝ)| < 2 * E →
      ∀ (a : ℕ), 1 ≤ a → a ∣ badProduct g ^ 2 →
      ∀ (b : ℕ), 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) →
      ∀ (c : ℝ), 1 < c →
        ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
            ((normalizedHeckeCoeff hδ n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
                (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
              liDualKernel (weight hδ) t
                (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
                  ((a : ℝ) * (level hδ : ℝ) * (e : ℝ) ^ 2)) c
          else 0‖ ≤
          C * ∑' j : ℕ, dualLengthEnvelope ((2 : ℝ) ^ j / dualNumeratorScale a b hδ E N t) *
            ∫ u : ℝ, ‖liPolynomial g hδ (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
              (u - t)‖ / (1 + |u|) ^ 8 := by
  classical
  have hblock : ∀ f : HolomorphicNewform, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t X U c : ℝ), 0 < X → 0 < U →
      -1 < c → ∀ (S : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ S, 0 < n) →
        ‖∑ n ∈ S, a n * (liCutoff ((n : ℝ) / U) : ℂ) * liDualKernel (weight f) t (X * n) c‖ ≤
          C * dualLengthEnvelope (X * U / (1 + |t|) ^ 2) *
            ∫ u : ℝ, ‖∑ n ∈ S, a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
              (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ / (1 + |u|) ^ 8 :=
    fun f => exists_norm_sum_liDualKernel_le (weight f) f.two_le_k
  choose Cf hCf hbf using hblock
  set H : Finset HolomorphicNewform :=
    ((fixedTwistOrbit g) ×ˢ (fixedDiscriminants g)).image (fun p => primitiveTwist p.1 p.2)
    with hH
  have hsum0 : 0 ≤ ∑ f ∈ H, Cf f := Finset.sum_nonneg fun f _ => hCf f
  refine ⟨256 * ∑ f ∈ H, Cf f, by positivity, ?_⟩
  intro h hh δ hδm hδ hδeq e _ _ _ _ E N t hE hN hEe heE a ha _ b hb1 _ c hc
  subst hδeq
  have hfH : primitiveTwist h δ ∈ H :=
    Finset.mem_image.2 ⟨(h, δ), Finset.mem_product.2 ⟨hh, hδm⟩, rfl⟩
  have hCle : Cf (primitiveTwist h δ) ≤ ∑ f ∈ H, Cf f :=
    Finset.single_le_sum (fun f _ => hCf f) hfH
  refine (norm_liDualSeries_le hRP g (primitiveTwist h δ) (hCf _) (hbf _) e E N t hE hN hEe heE
    a ha b hb1 c hc).trans ?_
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact tsum_nonneg fun j => mul_nonneg (dualLengthEnvelope_nonneg _)
    (MeasureTheory.integral_nonneg fun u => by positivity)

/-! ### Arithmetic preliminaries -/

private theorem coprime_badProduct_iff {g : HolomorphicNewform} {n : ℕ} :
    Nat.Coprime n (badProduct g) ↔ ∀ p ∈ badPrimes g, ¬ p ∣ n := by
  unfold badProduct
  rw [Nat.coprime_prod_right_iff]
  refine forall₂_congr fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]

/-- At an odd prime, `χ_Δ(p)` is `0` if `p ∣ Δ` and has square `1` otherwise. -/
private theorem quadraticCharacter_prime_cases (Δ : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ∣ Δ → quadraticCharacter Δ (p : ℤ) = 0) ∧
      (¬ (p : ℤ) ∣ Δ → quadraticCharacter Δ (p : ℤ) ^ 2 = 1) := by
  rw [quadraticCharacter_prime hp]
  unfold kroneckerLocal
  rw [ite_eq_right hp2]
  refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
  rw [ite_eq_right h]
  split_ifs <;> norm_num

/-! ### The reciprocal coefficients `μ_h` -/

/-- `μ_h(1) = 1`. -/
theorem reciprocalHeckeCoeff_one (h : HolomorphicNewform) : reciprocalHeckeCoeff h 1 = 1 := by
  simp [reciprocalHeckeCoeff]

/-- `μ_h(0) = 0`. -/
theorem reciprocalHeckeCoeff_zero (h : HolomorphicNewform) : reciprocalHeckeCoeff h 0 = 0 := by
  simp [reciprocalHeckeCoeff]

/-- `μ_h` is multiplicative. -/
theorem reciprocalHeckeCoeff_mul (h : HolomorphicNewform) {m n : ℕ} (hmn : Nat.Coprime m n) :
    reciprocalHeckeCoeff h (m * n) = reciprocalHeckeCoeff h m * reciprocalHeckeCoeff h n := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simp [reciprocalHeckeCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simp [reciprocalHeckeCoeff_zero]
  have hm0 : m ≠ 0 := hm.ne'
  have hn0 : n ≠ 0 := hn.ne'
  unfold reciprocalHeckeCoeff
  rw [ite_eq_right (mul_ne_zero hm0 hn0), ite_eq_right hm0, ite_eq_right hn0,
      Nat.Coprime.primeFactors_mul hmn,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hmn)]
  have key : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → ∀ p ∈ a.primeFactors,
      (a * b).factorization p = a.factorization p := by
    intro a b ha hb hab p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hpb : ¬ p ∣ b := fun hpd =>
      hpp.not_dvd_one (Nat.Coprime.gcd_eq_one hab ▸ Nat.dvd_gcd hpa hpd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  congr 1
  · exact Finset.prod_congr rfl fun p hp => by rw [key hm0 hn0 hmn p hp]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [mul_comm m n, key hn0 hm0 hmn.symm p hp]

/-- `μ_h(p) = -λ_h(p)`, `μ_h(p²) = 1_{p ∤ q_h}` and `μ_h(p^e) = 0` for `e ≥ 3`. -/
theorem reciprocalHeckeCoeff_prime_pow (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : e ≠ 0) :
    reciprocalHeckeCoeff h (p ^ e) =
      if e = 1 then -normalizedHeckeCoeff h p
      else if e = 2 then (if p ∣ level h then (0 : ℝ) else 1) else 0 := by
  unfold reciprocalHeckeCoeff
  rw [ite_eq_right (pow_ne_zero e hp.ne_zero), Nat.primeFactors_prime_pow he hp,
      Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

private theorem abs_reciprocalHeckeCoeff_le (h : HolomorphicNewform)
    (hlam : ∀ p : ℕ, p.Prime → |normalizedHeckeCoeff h p| ≤ 2) (n : ℕ) :
    |reciprocalHeckeCoeff h n| ≤ (n.divisors.card : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [reciprocalHeckeCoeff_zero]
  unfold reciprocalHeckeCoeff
  rw [ite_eq_right hn, Finset.abs_prod, Nat.card_divisors hn]
  push_cast
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  split_ifs with h1 h2 h3
  · rw [abs_neg, h1]; norm_num; exact hlam p hpp
  · rw [h2]; norm_num
  · rw [h2]; norm_num
  · simp only [abs_zero]; positivity

private theorem card_divisors_le_two_rpow (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 : (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast Squarefree.card_divisors_le_two_sqrt n
  have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  rw [← Real.sqrt_eq_rpow]
  linarith

/-- The coefficients `1_{(n,P_g)=1} μ_h(n) χ_Δ(n) n^{-z}` of `L^{(S_g)}(z, h ⊗ χ_Δ)⁻¹`. -/
private noncomputable def recipCoeff (g h : HolomorphicNewform) (Δ : ℤ) (z : ℂ) (n : ℕ) : ℂ :=
  open Classical in
  if Nat.Coprime n (badProduct g) then
    (reciprocalHeckeCoeff h n : ℂ) * quadraticCharacter Δ (n : ℤ) * (n : ℂ) ^ (-z)
  else 0

private theorem recipCoeff_zero (g h : HolomorphicNewform) (Δ : ℤ) (z : ℂ) :
    recipCoeff g h Δ z 0 = 0 := by
  simp [recipCoeff, reciprocalHeckeCoeff_zero]

private theorem recipCoeff_one (g h : HolomorphicNewform) (Δ : ℤ) (z : ℂ) :
    recipCoeff g h Δ z 1 = 1 := by
  have h1 : quadraticCharacter Δ ((1 : ℕ) : ℤ) = 1 := by
    rw [quadraticCharacter_natCast_of_ne_zero Δ one_ne_zero]; simp
  simp only [recipCoeff, Nat.coprime_one_left_eq_true, ite_true, reciprocalHeckeCoeff_one]
  rw [h1]; simp

private theorem recipCoeff_mul (g h : HolomorphicNewform) (Δ : ℤ) (z : ℂ) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    recipCoeff g h Δ z (m * n) = recipCoeff g h Δ z m * recipCoeff g h Δ z n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [recipCoeff_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [recipCoeff_zero]
  unfold recipCoeff
  by_cases hcm : Nat.Coprime m (badProduct g) <;> by_cases hcn : Nat.Coprime n (badProduct g)
  · rw [ite_eq_left (Nat.coprime_mul_iff_left.2 ⟨hcm, hcn⟩), ite_eq_left hcm, ite_eq_left hcn,
      reciprocalHeckeCoeff_mul h hmn,
      quadraticCharacter_natCast_mul Δ hm hn]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]
    ring
  · rw [ite_eq_right (fun h' => hcn (Nat.Coprime.coprime_mul_left h')), ite_eq_right hcn, mul_zero]
  · rw [ite_eq_right (fun h' => hcm (Nat.Coprime.coprime_mul_right h')), ite_eq_right hcm, zero_mul]
  · rw [ite_eq_right (fun h' => hcm (Nat.Coprime.coprime_mul_right h')), ite_eq_right hcm, zero_mul]

private theorem norm_recipCoeff_le (g h : HolomorphicNewform) (Δ : ℤ) (z : ℂ)
    (hlam : ∀ p : ℕ, p.Prime → |normalizedHeckeCoeff h p| ≤ 2) (n : ℕ) :
    ‖recipCoeff g h Δ z n‖ ≤ 2 * (n : ℝ) ^ (1 / 2 - z.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [recipCoeff_zero, norm_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  unfold recipCoeff
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_real, Real.norm_eq_abs, Complex.neg_re]
    have h1 := (abs_reciprocalHeckeCoeff_le h hlam n).trans (card_divisors_le_two_rpow n)
    have h2 := norm_quadraticCharacter_le_one Δ (n : ℤ)
    have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc |reciprocalHeckeCoeff h n| * ‖quadraticCharacter Δ (n : ℤ)‖ * (n : ℝ) ^ (-z.re)
        ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * 1 * (n : ℝ) ^ (-z.re) := by gcongr
      _ = 2 * (n : ℝ) ^ (1 / 2 - z.re) := by
          rw [mul_one, mul_assoc, ← Real.rpow_add hpos]; ring_nf
  · rw [norm_zero]; positivity

private theorem abs_normalizedHeckeCoeff_prime_le (hRP : RamanujanPetersson) (h :
    HolomorphicNewform) :
    ∀ p : ℕ, p.Prime → |normalizedHeckeCoeff h p| ≤ 2 := by
  intro p hp
  have := abs_normalizedHeckeCoeff_prime_pow_le hRP h p hp 1
  rw [pow_one] at this
  norm_num at this
  linarith

private theorem summable_norm_recipCoeff (hRP : RamanujanPetersson) (g h : HolomorphicNewform) (Δ :
    ℤ)
    {z : ℂ} (hz : 3 / 2 < z.re) : Summable (fun n => ‖recipCoeff g h Δ z n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_recipCoeff_le g h Δ z (abs_normalizedHeckeCoeff_prime_le hRP h))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left 2)

private theorem coprime_badProduct_of_not_mem {g : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes g) (e : ℕ) : Nat.Coprime (p ^ e) (badProduct g) := by
  apply Nat.Coprime.pow_left
  rw [coprime_badProduct_iff]
  intro q hq hqp
  have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases (Nat.dvd_prime hp).1 hqp with h1 | h1
  · exact hqq.one_lt.ne' h1
  · exact hpS (h1 ▸ hq)

/-- The local factor of the reciprocal series: `1` at `p ∈ S_g`, and `Q_{h ⊗ χ_Δ, p}(p^{-z})`
otherwise. -/
private theorem tsum_recipCoeff_prime_pow {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {Δ : ℤ} (hΔ : IsFundamental Δ) {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ∑' e : ℕ, recipCoeff g h Δ z (p ^ e) =
      if p ∈ badPrimes g then 1
      else (reciprocalLocalPolynomial (primitiveTwist h Δ) p).eval ((p : ℂ) ^ (-z)) := by
  have hzero : ∀ e ∉ Finset.range 3, recipCoeff g h Δ z (p ^ e) = 0 := by
    intro e he
    rw [Finset.mem_range, not_lt] at he
    unfold recipCoeff
    split_ifs
    · rw [reciprocalHeckeCoeff_prime_pow h hp (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
    · rfl
  rw [tsum_eq_sum hzero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    recipCoeff_one]
  split_ifs with hpS
  · have hnc : ∀ e : ℕ, 1 ≤ e → ¬ Nat.Coprime (p ^ e) (badProduct g) := by
      intro e he hc
      have hdvd : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hpS
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hc
      exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hdvd)
    simp only [recipCoeff, ite_eq_right (hnc 1 le_rfl), ite_eq_right (hnc 2 (by norm_num))]
    ring
  · have hph : ¬ p ∣ level h := not_dvd_level_of_mem_orbit hh hp hpS
    have hp2 : p ≠ 2 := fun h2 => hpS (h2 ▸ g.two_mem_badPrimes)
    have hμ1 : reciprocalHeckeCoeff h p = -normalizedHeckeCoeff h p := by
      simpa using reciprocalHeckeCoeff_prime_pow h hp (e := 1) one_ne_zero
    have hμ2 : reciprocalHeckeCoeff h (p ^ 2) = 1 := by
      rw [reciprocalHeckeCoeff_prime_pow h hp two_ne_zero]; simp [hph]
    have hχ2 : quadraticCharacter Δ ((p ^ 2 : ℕ) : ℤ) = quadraticCharacter Δ (p : ℤ) ^ 2 := by
      rw [pow_two, quadraticCharacter_natCast_mul Δ hp.ne_zero hp.ne_zero, pow_two]
    have hcp2 : ((p ^ 2 : ℕ) : ℂ) ^ (-z) = ((p : ℂ) ^ (-z)) ^ 2 := by
      rw [Nat.cast_pow, pow_two, Complex.natCast_mul_natCast_cpow, ← pow_two]
    simp only [recipCoeff]
    rw [ite_eq_left (coprime_badProduct_of_not_mem hp hpS 1),
      ite_eq_left (coprime_badProduct_of_not_mem hp hpS 2), pow_one, hμ1, hμ2, hχ2, hcp2]
    unfold reciprocalLocalPolynomial
    have h1 := primitiveTwist_prime_of_not_dvd h Δ hΔ p hp
    have h2 := primitiveTwist_prime_of_dvd h Δ hΔ p hp
    have hcases := quadraticCharacter_prime_cases Δ hp hp2
    by_cases hd : (p : ℤ) ∣ Δ
    · rw [hcases.1 hd]
      obtain ⟨hl0, hv⟩ := h2 hd hph
      have hΔ0 : Δ ≠ 0 := by
        rcases hΔ with h' | ⟨m, hm, _, _, rfl⟩
        · exact h'.1
        · exact mul_ne_zero (by norm_num) hm
      have hv1 : 1 ≤ padicValInt p Δ := by
        have : Fact p.Prime := ⟨hp⟩
        unfold padicValInt
        exact one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hΔ0)
          (Int.natCast_dvd.mp hd)
      have hdl : p ∣ level (primitiveTwist h Δ) := by
        have : Fact p.Prime := ⟨hp⟩
        rw [Nat.padicValNat_def] at hv
        exact dvd_of_one_le_multiplicity (by omega)
      simp [hl0, hdl]
    · have hcop := h1 hd
      have hv0 : padicValNat p (level (primitiveTwist h Δ)) = 0 := by
        rw [hcop.2, Nat.padicValNat_def]
        exact Nat.multiplicity_eq_zero_iff.2 (Or.inr (Or.inr hph))
      have hndl : ¬ p ∣ level (primitiveTwist h Δ) := by
        intro hdl
        have : Fact p.Prime := ⟨hp⟩
        have := one_le_multiplicity_of_dvd (HolomorphicNewform.level_ne_zero _) hdl
        rw [Nat.padicValNat_def] at hv0
        omega
      have hsq := hcases.2 hd
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hcop.1,
        ite_eq_right hndl]
      push_cast
      linear_combination (↑p ^ (-z)) ^ 2 * hsq

/-- `Q_{F,p}(p^{-z}) ≠ 0` for `Re z > 3/2` when `|λ_F(p)| ≤ 2`. -/
private theorem eval_reciprocalLocalPolynomial_ne_zero (F : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hlam : |normalizedHeckeCoeff F p| ≤ 2) {z : ℂ} (hz : 3 / 2 < z.re) :
    (reciprocalLocalPolynomial F p).eval ((p : ℂ) ^ (-z)) ≠ 0 := by
  set X : ℂ := (p : ℂ) ^ (-z) with hX
  set y : ℝ := ‖X‖ with hy
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hy0 : 0 ≤ y := norm_nonneg _
  have hyv : y = (p : ℝ) ^ (-z.re) := by
    rw [hy, hX, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hy2 : y ^ 2 ≤ 1 / 8 := by
    rw [hyv, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc (p : ℝ) ^ (-z.re * ((2 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
      _ = 1 / (p : ℝ) ^ 3 := by rw [Real.rpow_neg (by positivity)]; norm_cast; simp
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := pow_le_pow_left₀ (by norm_num) hp2 3
          norm_num at this ⊢
          linarith
  have hpos : 0 < 1 - 2 * y - y ^ 2 := by nlinarith
  intro h0
  unfold reciprocalLocalPolynomial at h0
  set c : ℂ := if p ∣ level F then 0 else 1 with hc
  have hc1 : ‖c‖ ≤ 1 := by rw [hc]; split_ifs <;> simp
  have heval : (1 : ℂ) - ((normalizedHeckeCoeff F p : ℝ) : ℂ) * X + c * X ^ 2 = 0 := by
    rw [← h0, hc]
    split_ifs <;> simp
  have hle : (1 : ℝ) ≤ 2 * y + y ^ 2 := by
    have h1 : (1 : ℂ) = ((normalizedHeckeCoeff F p : ℝ) : ℂ) * X - c * X ^ 2 := by
      linear_combination heval
    have : ‖(1 : ℂ)‖ ≤ ‖((normalizedHeckeCoeff F p : ℝ) : ℂ) * X‖ + ‖c * X ^ 2‖ := by
      rw [h1]; exact norm_sub_le _ _
    rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at this
    have h2 : |normalizedHeckeCoeff F p| * ‖X‖ ≤ 2 * y := by
      rw [← hy]; exact mul_le_mul_of_nonneg_right hlam hy0
    have h3 : ‖c‖ * ‖X‖ ^ 2 ≤ y ^ 2 := by
      rw [← hy]; nlinarith [sq_nonneg y]
    linarith
  linarith

/-- `L^{(S_g)}(z, h ⊗ χ_Δ) · ∑_n 1_{(n,P_g)=1} μ_h(n) χ_Δ(n) n^{-z} = 1` for `Re z > 3/2`. -/
private theorem deletedTwistL_mul_tsum_recipCoeff (hRP : RamanujanPetersson) {g h :
    HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {Δ : ℤ} (hΔ : IsFundamental Δ) {z : ℂ} (hz : 3 / 2 < z.re) :
    deletedTwistL h Δ (badPrimes g) z * ∑' n, recipCoeff g h Δ z n = 1 := by
  classical
  set F := primitiveTwist h Δ with hF
  set Q : ℕ → ℂ := fun p => (reciprocalLocalPolynomial F p).eval ((p : ℂ) ^ (-z)) with hQdef
  have hQ : ∀ p : ℕ, p.Prime → Q p ≠ 0 := fun p hp =>
    eval_reciprocalLocalPolynomial_ne_zero F hp (abs_normalizedHeckeCoeff_prime_le hRP F p hp) hz
  have hU := (unitaryL_hasProd_euler hRP F z (by linarith)).1
  have hM := EulerProduct.eulerProduct_hasProd (recipCoeff_one g h Δ z)
    (fun hmn => recipCoeff_mul g h Δ z hmn) (summable_norm_recipCoeff hRP g h Δ hz)
    (recipCoeff_zero g h Δ z)
  have hM' : HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ badPrimes g then 1 else Q p)
      (∑' n, recipCoeff g h Δ z n) := by
    convert hM using 1
    funext p
    rw [tsum_recipCoeff_prime_pow hh hΔ p.2 z]
  have hprod := hU.mul hM'
  set T : Finset Nat.Primes := (badPrimes g).subtype Nat.Prime with hT
  have hfin : HasProd (fun p : Nat.Primes => (Q p)⁻¹ * (if (p : ℕ) ∈ badPrimes g then 1 else Q p))
      (∏ p ∈ T, (Q p)⁻¹) := by
    have hfun : (fun p : Nat.Primes => (Q p)⁻¹ * (if (p : ℕ) ∈ badPrimes g then 1 else Q p)) =
        fun p : Nat.Primes => if (p : ℕ) ∈ badPrimes g then (Q p)⁻¹ else 1 := by
      funext p
      split_ifs
      · rw [mul_one]
      · exact inv_mul_cancel₀ (hQ p p.2)
    rw [hfun]
    have h1 := hasProd_prod_of_ne_finset_one (f := fun p : Nat.Primes =>
      if (p : ℕ) ∈ badPrimes g then (Q p)⁻¹ else 1) (s := T) (L := SummationFilter.unconditional _)
      (fun p hp => by
        rw [ite_eq_right]
        intro hpS
        exact hp (Finset.mem_subtype.mpr hpS))
    convert h1 using 1
    exact Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_subtype.mp hp)]
  have huniq := hprod.unique hfin
  have hT' : ∏ p ∈ T, (Q p)⁻¹ = ∏ p ∈ (badPrimes g).filter Nat.Prime, (Q p)⁻¹ :=
    Finset.prod_subtype_eq_prod_filter (fun p => (Q p)⁻¹)
  unfold deletedTwistL twistL
  calc (unitaryL F z * ∏ p ∈ (badPrimes g).filter Nat.Prime, Q p) * ∑' n, recipCoeff g h Δ z n
      = (unitaryL F z * ∑' n, recipCoeff g h Δ z n) *
          ∏ p ∈ (badPrimes g).filter Nat.Prime, Q p := by ring
    _ = (∏ p ∈ (badPrimes g).filter Nat.Prime, (Q p)⁻¹) *
          ∏ p ∈ (badPrimes g).filter Nat.Prime, Q p := by rw [huniq, hT']
    _ = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun p hp =>
          inv_mul_cancel₀ (hQ p (Finset.mem_filter.mp hp).2)

/-! ### The Gauss–Euler triple series -/

/-- The summand of `Z_h(α,β,γ;k₁,1)`, indexed by `(k₂, (n₁, n₂))`. -/
private noncomputable def gaussTerm (g h : HolomorphicNewform) (α β γ : ℂ) (k1 : ℤ)
    (x : ℕ × (ℕ × ℕ)) : ℂ :=
  open Classical in
  if 0 < x.1 then
    (if 0 < x.2.1 ∧ 0 < x.2.2 ∧ Nat.Coprime (x.2.1 * x.2.2) (1 * badProduct g) then
      ((normalizedHeckeCoeff h x.2.1 : ℝ) : ℂ) * ((normalizedHeckeCoeff h x.2.2 : ℝ) : ℂ) *
        quadraticGauss (k1 * (x.1 : ℤ) ^ 2) (x.2.1 * x.2.2) /
        (((x.2.1 : ℂ) ^ (1 + α)) * ((x.2.2 : ℂ) ^ (1 + β)) * ((x.1 : ℂ) ^ (2 * γ)))
    else 0)
  else 0

private theorem natCast_cpow_one_add {n : ℕ} (hn : 0 < n) (α : ℂ) :
    (n : ℂ) ^ (1 + α) = (n : ℂ) * (n : ℂ) ^ α := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]

private theorem norm_gaussTerm_le (g h : HolomorphicNewform) (α β γ : ℂ) (k1 : ℤ)
    (x : ℕ × (ℕ × ℕ)) :
    ‖gaussTerm g h α β γ k1 x‖ ≤
      2 * (‖(x.1 : ℂ) ^ (-(2 * γ))‖ *
        (‖((normalizedHeckeCoeff h x.2.1 : ℝ) : ℂ) * (x.2.1 : ℂ) ^ (-α)‖ *
          ‖((normalizedHeckeCoeff h x.2.2 : ℝ) : ℂ) * (x.2.2 : ℂ) ^ (-β)‖)) := by
  obtain ⟨k, n1, n2⟩ := x
  unfold gaussTerm
  dsimp only
  split_ifs with hk hn
  · obtain ⟨h1, h2, _⟩ := hn
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have h10 : (n1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have h20 : (n2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    have hG := norm_quadraticGauss_le_two_mul (k1 * (k : ℤ) ^ 2) (n1 * n2)
    have heq : ((normalizedHeckeCoeff h n1 : ℝ) : ℂ) * ((normalizedHeckeCoeff h n2 : ℝ) : ℂ) *
        quadraticGauss (k1 * (k : ℤ) ^ 2) (n1 * n2) /
        (((n1 : ℂ) ^ (1 + α)) * ((n2 : ℂ) ^ (1 + β)) * ((k : ℂ) ^ (2 * γ))) =
        (quadraticGauss (k1 * (k : ℤ) ^ 2) (n1 * n2) / ((n1 * n2 : ℕ) : ℂ)) *
          ((k : ℂ) ^ (-(2 * γ)) *
          ((((normalizedHeckeCoeff h n1 : ℝ) : ℂ) * (n1 : ℂ) ^ (-α)) *
            (((normalizedHeckeCoeff h n2 : ℝ) : ℂ) * (n2 : ℂ) ^ (-β)))) := by
      rw [natCast_cpow_one_add h1, natCast_cpow_one_add h2, Complex.cpow_neg, Complex.cpow_neg,
        Complex.cpow_neg]
      have : (n1 : ℂ) ^ α ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h10)
      have : (n2 : ℂ) ^ β ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h20)
      have : (k : ℂ) ^ (2 * γ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hk0)
      push_cast
      field_simp
    rw [heq, norm_mul, norm_mul, norm_mul]
    gcongr
    rw [norm_div, Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((n1 * n2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h1 h2
    rw [div_le_iff₀ hpos]
    exact hG
  · rw [norm_zero]; positivity
  · rw [norm_zero]; positivity

private theorem summable_norm_natCast_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ => ‖(k : ℂ) ^ (-w)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.summable_nat_rpow.2 (show -w.re < -1 by linarith))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero,
      Complex.zero_cpow (by intro h; rw [neg_eq_zero] at h; rw [h] at hw; norm_num at hw),
      norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
  · rw [Complex.norm_natCast_cpow_of_pos hk, Complex.neg_re]

private theorem summable_norm_gaussTerm (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {α β γ : ℂ} (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 / 2 < γ.re) (k1 : ℤ) :
    Summable (fun x => ‖gaussTerm g h α β γ k1 x‖) := by
  have hk := summable_norm_natCast_cpow_neg (w := 2 * γ) (by simp; linarith)
  have h1 := (hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP h α hα).1
  have h2 := (hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP h β hβ).1
  have h12 := Summable.mul_of_nonneg h1 h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hall := Summable.mul_of_nonneg hk h12 (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_gaussTerm_le g h α β γ k1)
    (hall.mul_left 2)

private theorem hasSum_gaussTerm (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {α β γ : ℂ} (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 / 2 < γ.re) (k1 : ℤ) :
    HasSum (gaussTerm g h α β γ k1) (gaussEulerSeries g h α β γ k1 1) := by
  have hs := (summable_norm_gaussTerm hRP g h hα hβ hγ k1).of_norm
  have hfib := hs.hasSum.prod_fiberwise (fun k => (hs.prod_factor k).hasSum)
  suffices heq : gaussEulerSeries g h α β γ k1 1 = ∑' x, gaussTerm g h α β γ k1 x by
    rw [heq]; exact hs.hasSum
  unfold gaussEulerSeries
  rw [ite_eq_left ⟨hα, hβ, hγ⟩, ← hfib.tsum_eq]
  congr 1
  funext k
  unfold gaussTerm
  split_ifs with hk
  · rfl
  · simp

/-! ### Regrouping the product of the three series -/

private theorem natCast_cpow_neg_half_add {n : ℕ} (hn : 0 < n) (α : ℂ) :
    (n : ℂ) ^ (-(1 / 2 + α)) = (n : ℂ) ^ (-α) * (((Real.sqrt (n : ℝ)) : ℝ) : ℂ)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -(1 / 2 + α) = -α + (-(1 / 2 : ℝ) : ℝ) by push_cast; ring, Complex.cpow_add _ _ hn0]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
    Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv]

private theorem residual_term_eq {a b n1 n2 k : ℕ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 < n1)
    (h2 : 0 < n2) (hk : 0 < k) (α β s A B L1 L2 G : ℂ) :
    (A * (a : ℂ) ^ (-(1 / 2 + α))) *
        ((B * (b : ℂ) ^ (-(1 / 2 + β))) *
          (L1 * L2 * G / ((n1 : ℂ) ^ (1 + α) * (n2 : ℂ) ^ (1 + β) * (k : ℂ) ^ (2 * s)))) =
      (A * B / ((Real.sqrt ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) * (L1 * L2 * G / ((n1 * n2 : ℕ) : ℂ)) *
        ((a * n1 : ℕ) : ℂ) ^ (-α) * ((b * n2 : ℕ) : ℂ) ^ (-β) * (k : ℂ) ^ (-(2 * s)) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h10 : (n1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h20 : (n2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsa : (Real.sqrt (a : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ha)
    exact_mod_cast this.ne'
  have hsb : (Real.sqrt (b : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hb)
    exact_mod_cast this.ne'
  have hpa : (a : ℂ) ^ α ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl ha0)
  have hpb : (b : ℂ) ^ β ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hb0)
  have hp1 : (n1 : ℂ) ^ α ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h10)
  have hp2 : (n2 : ℂ) ^ β ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h20)
  have hpk : (k : ℂ) ^ (2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hk0)
  rw [natCast_cpow_neg_half_add ha, natCast_cpow_neg_half_add hb, natCast_cpow_one_add h1,
    natCast_cpow_one_add h2, Nat.cast_mul a b, Real.sqrt_mul (Nat.cast_nonneg a),
    Nat.cast_mul a n1, Nat.cast_mul b n2, Nat.cast_mul n1 n2, Complex.natCast_mul_natCast_cpow,
    Complex.natCast_mul_natCast_cpow, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
    Complex.cpow_neg, Complex.cpow_neg]
  push_cast
  field_simp

/-- The product summand, indexed by `(a, (b, (k₂, (n₁, n₂))))`. -/
private noncomputable def residualProductTerm (g h : HolomorphicNewform) (α β s : ℂ) (k1 : ℤ)
    (x : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) : ℂ :=
  recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + α) x.1 *
    (recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + β) x.2.1 *
      gaussTerm g h α β s k1 x.2.2)

/-- The regrouping map `(a, b, k₂, n₁, n₂) ↦ (a n₁, b n₂, k₂)`. -/
private def residualRegroup (x : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) : ℕ × ℕ × ℕ :=
  (x.1 * x.2.2.2.1, x.2.1 * x.2.2.2.2, x.2.2.1)

private theorem residualProductTerm_ne_zero {g h : HolomorphicNewform} {α β s : ℂ} {k1 : ℤ}
    {x : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))} (hx : residualProductTerm g h α β s k1 x ≠ 0) :
    0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
      Nat.Coprime (x.1 * x.2.2.2.1 * (x.2.1 * x.2.2.2.2)) (badProduct g) := by
  obtain ⟨a, b, k, n1, n2⟩ := x
  unfold residualProductTerm at hx
  simp only at hx ⊢
  have hfa : recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + α) a ≠ 0 := left_ne_zero_of_mul hx
  have hr := right_ne_zero_of_mul hx
  have hfb : recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + β) b ≠ 0 := left_ne_zero_of_mul hr
  have hT : gaussTerm g h α β s k1 (k, n1, n2) ≠ 0 := right_ne_zero_of_mul hr
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact hfa (recipCoeff_zero _ _ _ _))
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact hfb (recipCoeff_zero _ _ _ _))
  have hca : Nat.Coprime a (badProduct g) := by
    by_contra hc; exact hfa (by unfold recipCoeff; rw [ite_eq_right hc])
  have hcb : Nat.Coprime b (badProduct g) := by
    by_contra hc; exact hfb (by unfold recipCoeff; rw [ite_eq_right hc])
  unfold gaussTerm at hT
  simp only at hT
  split_ifs at hT with hk hn
  · obtain ⟨h1, h2, hc⟩ := hn
    rw [one_mul] at hc
    refine ⟨ha, hb, hk, h1, h2, ?_⟩
    have : a * n1 * (b * n2) = (a * b) * (n1 * n2) := by ring
    rw [this]
    exact Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_left.2 ⟨hca, hcb⟩, hc⟩
  · exact absurd rfl hT
  · exact absurd rfl hT

private theorem tsum_fiber_residualProductTerm (g h : HolomorphicNewform) (α β s : ℂ) (k1 : ℤ)
    (r : ℕ × ℕ × ℕ) :
    ∑' x : ↑(residualRegroup ⁻¹' {r}), residualProductTerm g h α β s k1 x =
      gaussResidualCoeff g h k1 r.1 r.2.1 r.2.2 * (r.1 : ℂ) ^ (-α) * (r.2.1 : ℂ) ^ (-β) *
        (r.2.2 : ℂ) ^ (-(2 * s)) := by
  classical
  obtain ⟨r1, r2, r3⟩ := r
  by_cases hbad : r1 = 0 ∨ r2 = 0 ∨ r3 = 0 ∨ ¬ Nat.Coprime (r1 * r2) (badProduct g)
  · have hz : ∀ x : ↑(residualRegroup ⁻¹' {(r1, r2, r3)}),
        residualProductTerm g h α β s k1 x = 0 := by
      rintro ⟨⟨a, b, k, n1, n2⟩, hx⟩
      by_contra hne
      obtain ⟨ha, hb, hk, h1, h2, hc⟩ := residualProductTerm_ne_zero hne
      simp only [Set.mem_preimage, Set.mem_singleton_iff, residualRegroup, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      simp only at ha hb hk h1 h2 hc
      rcases hbad with h | h | h | h
      · exact absurd h (Nat.mul_pos ha h1).ne'
      · exact absurd h (Nat.mul_pos hb h2).ne'
      · exact absurd h hk.ne'
      · exact h hc
    simp only [hz, tsum_zero]
    unfold gaussResidualCoeff
    rw [ite_eq_left hbad]
    simp
  push Not at hbad
  obtain ⟨hr1, hr2, hr3, hcop⟩ := hbad
  set D : Finset (ℕ × ℕ) := r1.divisors ×ˢ r2.divisors with hD
  set ι : ℕ × ℕ → ℕ × (ℕ × (ℕ × (ℕ × ℕ))) :=
    fun ab => (ab.1, (ab.2, (r3, (r1 / ab.1, r2 / ab.2)))) with hι
  have hset : residualRegroup ⁻¹' {(r1, r2, r3)} = ↑(D.image ι) := by
    ext ⟨a, b, k, n1, n2⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, residualRegroup, Prod.mk.injEq,
      Finset.coe_image, Set.mem_image, Finset.mem_coe, hD, Finset.mem_product, Nat.mem_divisors,
      hι, Prod.exists]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
      refine ⟨a, b, ⟨⟨⟨n1, h1.symm⟩, hr1⟩, ⟨⟨n2, h2.symm⟩, hr2⟩⟩, ?_⟩
      subst h1 h2 h3
      simp [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ hb]
    · rintro ⟨a', b', ⟨⟨ha', _⟩, ⟨hb', _⟩⟩, h⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨Nat.mul_div_cancel' ha', Nat.mul_div_cancel' hb', rfl⟩
  have hinj : Set.InjOn ι ↑D := by
    intro x _ y _ hxy
    simp only [hι, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 hxy.2.1
  rw [hset, Finset.tsum_subtype' (D.image ι) (residualProductTerm g h α β s k1),
    Finset.sum_image hinj, hD, Finset.sum_product]
  unfold gaussResidualCoeff
  rw [ite_eq_right (by push Not; exact ⟨hr1, hr2, hr3, hcop⟩), Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only at ha hb ⊢
  have hadvd := Nat.dvd_of_mem_divisors ha
  have hbdvd := Nat.dvd_of_mem_divisors hb
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
  have hn1 : 0 < r1 / a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr1) hadvd) ha0
  have hn2 : 0 < r2 / b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr2) hbdvd) hb0
  have hr3' : 0 < r3 := Nat.pos_of_ne_zero hr3
  have ca : Nat.Coprime a (badProduct g) :=
    Nat.Coprime.coprime_dvd_left (dvd_trans hadvd (dvd_mul_right r1 r2)) hcop
  have cb : Nat.Coprime b (badProduct g) :=
    Nat.Coprime.coprime_dvd_left (dvd_trans hbdvd (dvd_mul_left r2 r1)) hcop
  have cn : Nat.Coprime (r1 / a * (r2 / b)) (1 * badProduct g) := by
    rw [one_mul]
    exact Nat.Coprime.coprime_dvd_left
      (mul_dvd_mul (Nat.div_dvd_of_dvd hadvd) (Nat.div_dvd_of_dvd hbdvd)) hcop
  have e1 : ((r1 : ℕ) : ℂ) ^ (-α) = ((a * (r1 / a) : ℕ) : ℂ) ^ (-α) := by
    rw [Nat.mul_div_cancel' hadvd]
  have e2 : ((r2 : ℕ) : ℂ) ^ (-β) = ((b * (r2 / b) : ℕ) : ℂ) ^ (-β) := by
    rw [Nat.mul_div_cancel' hbdvd]
  unfold residualProductTerm recipCoeff gaussTerm
  simp only [hι]
  rw [ite_eq_left ca, ite_eq_left cb, ite_eq_left hr3', ite_eq_left ⟨hn1, hn2, cn⟩, e1, e2,
    residual_term_eq ha0 hb0 hn1 hn2 hr3']
  ring

/-- **Dirichlet series of the regularized residual.** For `h ∈ ℋ_g`, signed squarefree `k₁ ≠ 0`,
`Re α, Re β > 1` and `Re s > 1/2`, the triple series
`∑_{r₁,r₂,r₃ ≥ 1} C_h(k₁; r₁, r₂, r₃) r₁^{-α} r₂^{-β} r₃^{-2s}` converges (unconditionally, i.e.
absolutely) and its sum is `Y_h(α, β, s; k₁, 1)`. Terms with a zero coordinate vanish
(`gaussResidualCoeff` is `0` there), so the sum may run over `ℕ³`. -/
theorem hasSum_gaussResidualCoeff (hRP : RamanujanPetersson) (g h : HolomorphicNewform) (hh : h ∈
    fixedTwistOrbit g)
    (k1 : ℤ) (hk1 : Squarefree k1) (hk1' : k1 ≠ 0) (α β s : ℂ) (hα : 1 < α.re) (hβ : 1 < β.re)
    (hs : 1 / 2 < s.re) :
    HasSum
      (fun r : ℕ × ℕ × ℕ => gaussResidualCoeff g h k1 r.1 r.2.1 r.2.2 * (r.1 : ℂ) ^ (-α) *
        (r.2.1 : ℂ) ^ (-β) * (r.2.2 : ℂ) ^ (-(2 * s)))
      (gaussEulerResidual g h α β s k1 1) := by
  have hΔ := LiNumerator.isFundamental_frequencyDiscriminant hk1 hk1'
  have hz1 : 3 / 2 < (1 / 2 + α).re := by simp; linarith
  have hz2 : 3 / 2 < (1 / 2 + β).re := by simp; linarith
  have hf1n := summable_norm_recipCoeff hRP g h (frequencyDiscriminant k1) hz1
  have hf2n := summable_norm_recipCoeff hRP g h (frequencyDiscriminant k1) hz2
  have hTn := summable_norm_gaussTerm hRP g h hα hβ hs k1
  have hT := hasSum_gaussTerm hRP g h hα hβ hs k1
  have hinner := HasSum.mul hf2n.of_norm.hasSum hT (summable_mul_of_summable_norm hf2n hTn)
  have hinnern := Summable.mul_norm hf2n hTn
  have hall := HasSum.mul hf1n.of_norm.hasSum hinner
    (summable_mul_of_summable_norm hf1n hinnern)
  have hfib := hall.tsum_fiberwise residualRegroup
  have hL1 := deletedTwistL_mul_tsum_recipCoeff hRP hh hΔ hz1
  have hL2 := deletedTwistL_mul_tsum_recipCoeff hRP hh hΔ hz2
  have hfac := gaussEulerSeries_eq_mul_residual hRP g h hh hk1' hk1 (a := 1) le_rfl hα hβ hs
  have hY : gaussEulerResidual g h α β s k1 1 =
      (∑' n, recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + α) n) *
        ((∑' n, recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + β) n) *
          gaussEulerSeries g h α β s k1 1) := by
    rw [hfac]
    linear_combination
      (-(gaussEulerResidual g h α β s k1 1 *
          deletedTwistL h (frequencyDiscriminant k1) (badPrimes g) (1 / 2 + β) *
          ∑' n, recipCoeff g h (frequencyDiscriminant k1) (1 / 2 + β) n)) * hL1 -
        gaussEulerResidual g h α β s k1 1 * hL2
  have key : (fun r : ℕ × ℕ × ℕ => gaussResidualCoeff g h k1 r.1 r.2.1 r.2.2 * (r.1 : ℂ) ^ (-α) *
        (r.2.1 : ℂ) ^ (-β) * (r.2.2 : ℂ) ^ (-(2 * s))) =
      fun r => ∑' x : ↑(residualRegroup ⁻¹' {r}), residualProductTerm g h α β s k1 x :=
    funext fun r => (tsum_fiber_residualProductTerm g h α β s k1 r).symm
  rw [key, hY]
  exact hfib

/-! ### The smaller-conductor estimate -/

/-- **Strict conductor decrease in the outer induction.** For real `M, N > 0`, `A ≥ 1` and real `t`,
`4 K(A_infl(A, M, N, t) M, N) ≤ M / (A (1 + |t|)³)`. -/
theorem four_mul_liFrequencyCap_le (M N A t : ℝ) (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A) :
    4 * liFrequencyCap (inflationParameter A M N t * M) N ≤ M / (A * (1 + |t|) ^ 3) := by
  let c := A * (1 + |t|) ^ 3
  let m := max 1 (N / M)
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hc1 : 0 < 1 + |t| := by positivity
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hApos (pow_pos hc1 3)
  have hm0 : 0 ≤ m := by
    dsimp [m]
    exact le_trans zero_le_one (le_max_left _ _)
  have hdle : N / M ≤ m := by
    dsimp [m]
    exact le_max_right 1 (N / M)
  have hNle : N ≤ m * M := (div_le_iff₀ hM).mp hdle
  have hN20 : 0 ≤ N := hN.le
  have hmM0 : 0 ≤ m * M := mul_nonneg hm0 hM.le
  have hN2 : N ^ 2 ≤ m ^ 2 * M ^ 2 := by
    have hsq := sq_le_sq' (le_trans (neg_nonpos.mpr hmM0) hN20) hNle
    ring_nf at hsq ⊢
    exact hsq
  have hXM : inflationParameter A M N t * M = c * (m ^ 2 * M) := by
    dsimp [c, m, inflationParameter]
    ring
  have hpos : 0 < c * (m ^ 2 * M) := by positivity
  calc
    4 * liFrequencyCap (inflationParameter A M N t * M) N
        = 4 * (N ^ 2 / (4 * (c * (m ^ 2 * M)))) := by
          unfold liFrequencyCap
          rw [hXM]
    _ = N ^ 2 / (c * (m ^ 2 * M)) := by
          field_simp [hpos.ne']
    _ ≤ M / c := by
          rw [div_le_div_iff₀ hpos hc]
          nlinarith [hN2]

end AnalyticRankExpDecay

end
