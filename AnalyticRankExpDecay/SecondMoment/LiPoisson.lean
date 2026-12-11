module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Majorization

/-!
# The Euler product of `L(z, g)` and the Poisson decomposition of the smoothed Li moment

For `Re z > 1` the unitary `L`-function of a newform is the absolutely convergent Euler product
`L(z, g) = ∏_p Q_{g,p}(p^{-z})⁻¹`: the local generating series `∑_e λ_g(p^e) x^e` equals
`Q_{g,p}(x)⁻¹` for `|x| < 1`, by the Hecke recursion and Deligne's bound.

The smoothed Li moment `𝒮_h(X, N, t) = ∑_m F(m/X) |P_h(m; N, t)|²`, with `F = liMajorant`,
splits as `𝒵_h(X, N, t) + X 𝒯_h(X, N, t)`, a zero-frequency and a nonzero-frequency term. Expanding
`|P_h|²` as a double sum over `n₁, n₂ ≤ 2N` coprime to the bad primes, the sum over `m` of
`χ_m(n₁ n₂) F(m/X)` is evaluated by Poisson summation in `m` modulo the odd number `n = n₁ n₂`:
the frequency `0` gives the local density `∏_{p ∣ n} (1 - 1/p)` when `n` is a square and `0`
otherwise, and the frequency `k ≠ 0` gives the Gauss sum `G_k(n) / n` times `F̂(k X / n)`.

## Main results

* `unitaryL_hasProd_euler`: the Euler product of `L(z, g)` on `Re z > 1`.
* `smoothedLiMoment_eq_zero_add_nonzero`: `𝒮_h(X, N, t) = 𝒵_h(X, N, t) + X 𝒯_h(X, N, t)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology

/-! ### The Euler product -/

/-- For a prime `p` and `z ∈ ℂ` with `|z| < 1`, `∑_{h ≥ 0} λ_f(p^h) z^h = Q_{f,p}(z)⁻¹`. -/
theorem hasSum_local_coefficients (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun h : ℕ => ((normalizedHeckeCoeff f (p ^ h) : ℝ) : ℂ) * z ^ h)
      (((reciprocalLocalPolynomial f p).eval z)⁻¹) := by
  set α : ℂ := satakeAlpha f p
  set β : ℂ := satakeBeta f p
  -- `|α z|, |β z| < 1` by Deligne's bound.
  have hlt {γ : ℂ} (hγ : ‖γ‖ ≤ 1) : ‖γ * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hγ).trans_lt hz
  have hαz := hlt (hRP.norm_satake_le_one f p hp).1
  have hβz := hlt (hRP.norm_satake_le_one f p hp).2
  -- The Cauchy product of the two geometric series.
  have hgeomα := hasSum_geometric_of_norm_lt_one hαz
  have hgeomβ := hasSum_geometric_of_norm_lt_one hβz
  have hnα : Summable (fun i : ℕ => ‖(α * z) ^ i‖) := by
    simpa [norm_pow] using summable_geometric_of_norm_lt_one hαz
  have hnβ : Summable (fun i : ℕ => ‖(β * z) ^ i‖) := by
    simpa [norm_pow] using summable_geometric_of_norm_lt_one hβz
  have hpair : Summable (fun x : ℕ × ℕ => (α * z) ^ x.1 * (β * z) ^ x.2) :=
    Summable.of_norm (Summable.mul_norm hnα hnβ)
  have hcauchy : HasSum
      (fun h : ℕ => ∑ i ∈ Finset.range (h + 1), (α * z) ^ i * (β * z) ^ (h - i))
      ((1 - α * z)⁻¹ * (1 - β * z)⁻¹) := by
    rw [← hgeomα.tsum_eq, ← hgeomβ.tsum_eq,
      hgeomα.summable.tsum_mul_tsum_eq_tsum_sum_range hgeomβ.summable hpair]
    exact (summable_sum_mul_range_of_summable_mul hpair).hasSum
  rw [reciprocalLocalPolynomial_eval_eq_satake, mul_inv]
  convert hcauchy using 1
  funext h
  -- The prime-power coefficient formula.
  rw [normalizedHeckeCoeff_prime_pow f hp h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hih : i + (h - i) = h := by have := Finset.mem_range.mp hi; omega
  rw [mul_pow, mul_pow, ← hih, pow_add, hih]
  ring

/-- For `Re z > 1`, `L(z, g) = ∏_p Q_{g,p}(p^{-z})⁻¹`, with absolute convergence: the Euler
product over the primes converges (unconditionally) to `L(z, g)`, and the factors minus one are
absolutely summable. -/
theorem unitaryL_hasProd_euler (hRP : RamanujanPetersson) (g : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes =>
        (((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-z)))⁻¹)) (unitaryL g z) ∧
      Summable (fun p : Nat.Primes =>
        ‖((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-z)))⁻¹ - 1‖) := by
  set f : ℕ → ℂ := fun n => ((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z) with hfdef
  obtain ⟨hsum, hL⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP g z hz
  have hf0 : f 0 = 0 := by
    simp [hfdef, normalizedHeckeCoeff]
  have hf1 : f 1 = 1 := by
    simp [hfdef, ofReal_normalizedHeckeCoeff_one]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hf0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf0]
    simp only [hfdef]
    rw [ofReal_normalizedHeckeCoeff_mul_of_coprime g hm hn hmn, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  -- The local factor at `p` is the sum of the prime-power terms.
  have hnormp : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-z)‖ < 1 := by
    intro p
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    simp only [Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hloc : ∀ p : Nat.Primes, (∑' e : ℕ, f ((p : ℕ) ^ e)) =
      ((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-z)))⁻¹ := by
    intro p
    refine HasSum.tsum_eq ?_
    convert hasSum_local_coefficients hRP g p.2 _ (hnormp p) using 1
    funext e
    simp only [hfdef]
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  refine ⟨?_, ?_⟩
  · have hprod := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
    rw [hL.tsum_eq] at hprod
    simpa only [hloc] using hprod
  · -- `‖Q⁻¹ - 1‖ ≤ 12 p^{-Re z}`, by Deligne's bound.
    have hbound : ∀ p : Nat.Primes,
        ‖((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-z)))⁻¹ - 1‖ ≤
          12 * ((p : ℕ) : ℝ) ^ (-z.re) := by
      intro p
      set x : ℂ := ((p : ℕ) : ℂ) ^ (-z) with hxdef
      have hxn : ‖x‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
        rw [hxdef, Complex.norm_natCast_cpow_of_pos p.2.pos]
        simp
      have hxhalf : ‖x‖ ≤ 1 / 2 := by
        rw [hxn]
        have h2p : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
        calc ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / ((p : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2p
      have hαb := (hRP.norm_satake_le_one g (p : ℕ) p.2).1
      have hβb := (hRP.norm_satake_le_one g (p : ℕ) p.2).2
      have hA : 1 / 2 ≤ ‖1 - satakeAlpha g p * x‖ := by
        have h1 : ‖satakeAlpha g p * x‖ ≤ 1 / 2 := by
          rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg (satakeAlpha g p)]
        have := norm_sub_norm_le (1 : ℂ) (satakeAlpha g p * x)
        rw [norm_one] at this
        linarith
      have hB : 1 / 2 ≤ ‖1 - satakeBeta g p * x‖ := by
        have h1 : ‖satakeBeta g p * x‖ ≤ 1 / 2 := by
          rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg (satakeBeta g p)]
        have := norm_sub_norm_le (1 : ℂ) (satakeBeta g p * x)
        rw [norm_one] at this
        linarith
      have hQ := reciprocalLocalPolynomial_eval_eq_satake g (p : ℕ) x
      set Q : ℂ := (reciprocalLocalPolynomial g (p : ℕ)).eval x
      have hQn : 1 / 4 ≤ ‖Q‖ := by
        rw [hQ, norm_mul]
        nlinarith
      have hQ0 : Q ≠ 0 := by
        intro h; rw [h, norm_zero] at hQn; norm_num at hQn
      have h1Q : ‖1 - Q‖ ≤ 3 * ‖x‖ := by
        have : 1 - Q = (satakeAlpha g p + satakeBeta g p) * x -
            (satakeAlpha g p * satakeBeta g p) * x * x := by
          rw [hQ]; ring
        rw [this]
        calc ‖(satakeAlpha g p + satakeBeta g p) * x -
              (satakeAlpha g p * satakeBeta g p) * x * x‖
            ≤ ‖(satakeAlpha g p + satakeBeta g p) * x‖ +
              ‖(satakeAlpha g p * satakeBeta g p) * x * x‖ := norm_sub_le _ _
          _ ≤ (‖satakeAlpha g p‖ + ‖satakeBeta g p‖) * ‖x‖ +
              (‖satakeAlpha g p‖ * ‖satakeBeta g p‖) * ‖x‖ * ‖x‖ := by
              gcongr
              · rw [norm_mul]; gcongr; exact norm_add_le _ _
              · rw [norm_mul, norm_mul, norm_mul]
          _ ≤ 2 * ‖x‖ + 1 * ‖x‖ * 1 := by
              have hx0 := norm_nonneg x
              have hab : ‖satakeAlpha g p‖ * ‖satakeBeta g p‖ ≤ 1 := by
                nlinarith [norm_nonneg (satakeAlpha g p), norm_nonneg (satakeBeta g p)]
              have hxx : ‖x‖ ≤ 1 := by linarith
              nlinarith [mul_le_mul hab hxx hx0 zero_le_one]
          _ = 3 * ‖x‖ := by ring
      have heq : Q⁻¹ - 1 = (1 - Q) / Q := by field_simp
      rw [heq, norm_div, ← hxn]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg x, norm_nonneg (1 - Q)]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound ?_
    exact (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 12

/-! ### The Poisson decomposition of the smoothed Li moment -/

/-- The Li majorant as a complex Schwartz function. -/
private theorem exists_schwartz_liMajorant :
    ∃ FS : SchwartzMap ℝ ℂ, ∀ x, FS x = (liMajorant x : ℂ) := by
  obtain ⟨-, -, ⟨f, hf⟩, -, -⟩ := liMajorant_spec
  refine ⟨⟨fun x => (f x : ℂ), ?_, ?_⟩, fun x => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp f.smooth'
  · intro k n
    obtain ⟨C, hCk⟩ := f.decay' k n
    refine ⟨C, fun x => ?_⟩
    have hn : ‖iteratedFDeriv ℝ n (fun x => (f x : ℂ)) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
      have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        ((f.smooth (⊤ : ℕ∞)).contDiffAt (x := x)) (i := n) (by exact_mod_cast le_top)
      simpa [Function.comp_def] using this
    rw [hn]
    exact hCk x
  · change ((f x : ℝ) : ℂ) = _
    rw [hf]

/-- `m ↦ F_Li(m/X)` is absolutely summable over `ℤ`. -/
private theorem summable_liMajorant_int_div {X : ℝ} (hX : 0 < X) :
    Summable (fun m : ℤ => |liMajorant ((m : ℝ) / X)|) := by
  obtain ⟨-, -, ⟨f, hf⟩, -, -⟩ := liMajorant_spec
  obtain ⟨C0, -, hC0⟩ := f.decay 0 0
  obtain ⟨C2, -, hC2⟩ := f.decay 2 0
  have hb : ∀ m : ℤ, |liMajorant ((m : ℝ) / X)| ≤
      C2 * X ^ 2 * (1 / (m : ℝ) ^ 2) + (if m = 0 then C0 else 0) := by
    intro m
    have h0 := hC0 ((m : ℝ) / X)
    have h2 := hC2 ((m : ℝ) / X)
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 h2
    rw [← hf]
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, zero_div, ite_true] at h0 ⊢
      norm_num
      exact h0
    · rw [ite_eq_right hm, add_zero]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hsq : 0 < ((m : ℝ) / X) ^ 2 := by positivity
      have h2' : |f ((m : ℝ) / X)| ≤ C2 / ((m : ℝ) / X) ^ 2 := by
        rw [le_div_iff₀ hsq]
        rw [sq_abs] at h2
        linarith [h2]
      calc |f ((m : ℝ) / X)| ≤ C2 / ((m : ℝ) / X) ^ 2 := h2'
        _ = C2 * X ^ 2 * (1 / (m : ℝ) ^ 2) := by field_simp
  refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) hb ?_
  refine Summable.add ((Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _) ?_
  exact summable_of_ne_finset_zero (s := {0}) (fun m hm => by
    rw [Finset.mem_singleton] at hm; simp [hm])

private theorem conj_kroneckerLocal (Δ : ℤ) (p : ℕ) :
    (starRingEnd ℂ) (kroneckerLocal Δ p) = kroneckerLocal Δ p := by
  unfold kroneckerLocal
  split_ifs <;> simp

private theorem conj_quadraticCharacter_natCast (Δ : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (starRingEnd ℂ) (quadraticCharacter Δ (n : ℤ)) = quadraticCharacter Δ (n : ℤ) := by
  rw [quadraticCharacter_natCast_of_ne_zero Δ hn, Finsupp.prod, map_prod]
  apply Finset.prod_congr rfl
  intro p _
  rw [map_pow, conj_kroneckerLocal]

private theorem conj_natCast_cpow (n : ℕ) (s : ℂ) :
    (starRingEnd ℂ) ((n : ℂ) ^ s) = (n : ℂ) ^ ((starRingEnd ℂ) s) := by
  have h := Complex.cpow_conj (n : ℂ) s (by
    rw [Complex.natCast_arg]; exact Real.pi_pos.ne)
  rw [h, Complex.conj_natCast]

/-- `|P_h(m;N,t)|² = ∑_{n₁,n₂ ≤ 2N, (n₁n₂,P_g)=1} (pair coefficient) χ_m(n₁n₂)`. -/
private theorem normSq_liPolynomialG (g h : HolomorphicNewform) (m : ℤ) {N : ℝ} (hN : 0 < N)
    (t : ℝ) :
    ((‖liPolynomialG g h m N t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        if Nat.Coprime (n₁ * n₂) (badProduct g) then
          liPairCoefficient h N t n₁ n₂ * quadraticCharacter m ((n₁ * n₂ : ℕ) : ℤ)
        else 0 := by
  classical
  set a : ℕ → ℂ := fun n => if Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * ((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)
      else 0 with ha
  have hP : liPolynomialG g h m N t = ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, a n := by
    unfold liPolynomialG liPolynomial
    symm
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
    · intro n _ hn'
      have hlt : ⌊2 * N⌋₊ < n := by
        by_contra hle
        push Not at hle
        apply hn'
        rw [Finset.mem_Icc]
        refine ⟨?_, hle⟩
        by_contra h0
        push Not at h0
        have : n = 0 := by omega
        subst this
        simp_all
      have h2N : 2 * N < n := (Nat.floor_lt (by linarith)).mp hlt
      have hG : liCutoff ((n : ℝ) / N) = 0 := by
        apply liCutoff_eq_zero_of_ge
        rw [le_div_iff₀ hN]
        linarith
      simp only [ha]
      split_ifs <;> simp [hG]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hP, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n₁ hn₁
  apply Finset.sum_congr rfl
  intro n₂ hn₂
  have hn₁0 : n₁ ≠ 0 := by rw [Finset.mem_Icc] at hn₁; omega
  have hn₂0 : n₂ ≠ 0 := by rw [Finset.mem_Icc] at hn₂; omega
  by_cases h₁ : Nat.Coprime n₁ (badProduct g)
  · by_cases h₂ : Nat.Coprime n₂ (badProduct g)
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨h₁, h₂⟩)]
      simp only [ha, ite_eq_left h₁, ite_eq_left h₂, map_mul, Complex.conj_ofReal,
          conj_quadraticCharacter_natCast m hn₂0,
        conj_natCast_cpow]
      have hc : (starRingEnd ℂ) (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
          -((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
        have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
          simpa using Complex.conj_ofReal (2 : ℝ)
        simp [map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I, h2]
        ring
      rw [hc, quadraticCharacter_natCast_mul m hn₁0 hn₂0, Complex.cpow_neg,
        show -(1 / 2 : ℂ) - (t : ℂ) * Complex.I = -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) by ring,
        Complex.cpow_neg]
      unfold liPairCoefficient
      ring
    · have : ¬ Nat.Coprime (n₁ * n₂) (badProduct g) := fun hc =>
        h₂ (Nat.coprime_mul_iff_left.mp hc).2
      rw [ite_eq_right this]
      simp [ha, h₂]
  · have : ¬ Nat.Coprime (n₁ * n₂) (badProduct g) := fun hc =>
      h₁ (Nat.coprime_mul_iff_left.mp hc).1
    rw [ite_eq_right this]
    simp [ha, h₁]

private theorem odd_of_coprime_badProduct (g : HolomorphicNewform) {n : ℕ}
    (hcop : Nat.Coprime n (badProduct g)) : Odd n := by
  have h2 : 2 ∈ badPrimes g := by
    unfold badPrimes
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, dvd_mul_right 2 _, ?_⟩
    have := g.one_le_q
    unfold level
    omega
  have hd : 2 ∣ badProduct g := Finset.dvd_prod_of_mem _ h2
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right hd hcop)

/-- Poisson summation for one odd product `n`, split into the zero and nonzero frequencies. -/
private theorem poisson_quadraticCharacter_liMajorant
    (g : HolomorphicNewform) {X : ℝ}
    (hX : 0 < X) {n : ℕ} (hn0 : n ≠ 0) (hcop : Nat.Coprime n (badProduct g)) :
    ∑' m : ℤ, quadraticCharacter m (n : ℤ) * ((liMajorant ((m : ℝ) / X) : ℝ) : ℂ) =
      (X : ℂ) * arithmeticFourier (fun x => (liMajorant x : ℂ)) 0 *
          (if IsSquare n then ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℂ)) else 0) +
        (X : ℂ) * ∑' k : {k : ℤ // k ≠ 0},
          (quadraticGauss k.1 n / (n : ℂ)) *
            arithmeticFourier (fun x => (liMajorant x : ℂ)) ((k.1 : ℝ) * X / (n : ℝ)) := by
  obtain ⟨FS, hFS⟩ := exists_schwartz_liMajorant
  obtain ⟨heven, -, -, -, hfour⟩ := liMajorant_spec
  have hodd := odd_of_coprime_badProduct g hcop
  have hFF : (FS : ℝ → ℂ) = fun x => (liMajorant x : ℂ) := funext hFS
  have hFeven : ∀ x : ℝ, FS (-x) = FS x := by
    intro x
    rw [hFS, hFS, heven x]
  have hpois := tsum_quadraticCharacter_mul_eq_tsum_quadraticGauss FS hFeven n hodd X hX
  have hL : (∑' m : ℤ, quadraticCharacter m (n : ℤ) * ((liMajorant ((m : ℝ) / X) : ℝ) : ℂ)) =
      ∑' m : ℤ, quadraticCharacter m (n : ℤ) * FS ((m : ℝ) / X) := by
    apply tsum_congr
    intro m
    rw [hFS]
  rw [hL, hpois, hFF]
  set φk : ℤ → ℂ := fun k => quadraticGauss k n *
    arithmeticFourier (fun x => (liMajorant x : ℂ)) ((k : ℝ) * X / (n : ℝ)) with hφk
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hsumm : Summable φk := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-⌈(n : ℝ) / X⌉) ⌈(n : ℝ) / X⌉) ?_
    intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    have hbig : (n : ℝ) / X < |(k : ℝ)| := by
      rcases hk with hk | hk
      · have h1 : (k : ℝ) < -⌈(n : ℝ) / X⌉ := by exact_mod_cast hk
        have h2 := Int.le_ceil ((n : ℝ) / X)
        rw [abs_of_neg (by linarith [div_pos hn' hX])]
        linarith
      · have h1 : (⌈(n : ℝ) / X⌉ : ℝ) < k := by exact_mod_cast hk
        have h2 := Int.le_ceil ((n : ℝ) / X)
        rw [abs_of_pos (by linarith [div_pos hn' hX])]
        linarith
    simp only [hφk]
    rw [hfour, mul_zero]
    rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hn']
    rw [div_lt_iff₀ hX] at hbig
    rw [lt_div_iff₀ hn']
    nlinarith
  have hsplit := hsumm.tsum_subtype_add_tsum_subtype_compl ({0} : Set ℤ)
  rw [tsum_singleton] at hsplit
  have hcompl : (∑' x : (({0} : Set ℤ)ᶜ : Set ℤ), φk x) =
      ∑' k : {k : ℤ // k ≠ 0}, φk k.1 := rfl
  rw [← hsplit, hcompl]
  have hφ0 : φk 0 = quadraticGauss 0 n * arithmeticFourier (fun x => (liMajorant x : ℂ)) 0 := by
    simp [hφk]
  rw [hφ0, quadraticGauss_zero_eq n hodd]
  have htot : ((Nat.totient n : ℕ) : ℂ) = (n : ℂ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℂ)) := by
    have := congrArg (fun q : ℚ => (q : ℂ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at this
    simpa [one_div] using this
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_add]
  congr 1
  · split_ifs
    · rw [htot]
      field_simp
    · ring
  · rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [hφk]
    field_simp

/-- For `X, N > 0`, `𝒮_h(X,N,t) = 𝒵_h(X,N,t) + X 𝒯_h(X,N,t)`, with the real left side embedded in
`ℂ`. The identity holds for every newform `h`, not only for `h ∈ ℋ_g`. -/
theorem smoothedLiMoment_eq_zero_add_nonzero (g h : HolomorphicNewform)
    (X N t : ℝ) (hX : 0 < X) (hN : 0 < N) :
    ((smoothedLiMoment g h X N t : ℝ) : ℂ) = liZeroTerm g h X N t + (X : ℂ) *
        liNonzeroTerm g h X N t := by
  classical
  set I := Finset.Icc 1 ⌊2 * N⌋₊ with hI
  set T : ℕ × ℕ → ℤ → ℂ := fun x m =>
    if Nat.Coprime (x.1 * x.2) (badProduct g) then
      liPairCoefficient h N t x.1 x.2 *
        (quadraticCharacter m ((x.1 * x.2 : ℕ) : ℤ) * ((liMajorant ((m : ℝ) / X) : ℝ) : ℂ))
    else 0 with hT
  have hsum := summable_liMajorant_int_div hX
  have hm : ∀ m : ℤ, (((liMajorant ((m : ℝ) / X) * ‖liPolynomialG g h m N t‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x ∈ I ×ˢ I, T x m := by
    intro m
    rw [Complex.ofReal_mul, normSq_liPolynomialG g h m hN t, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n₂ _
    simp only [hT]
    split_ifs <;> ring
  have hTs : ∀ x ∈ I ×ˢ I, Summable (T x) := by
    intro x hx
    rw [Finset.mem_product, hI, Finset.mem_Icc, Finset.mem_Icc] at hx
    have hx0 : x.1 * x.2 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    by_cases hc : Nat.Coprime (x.1 * x.2) (badProduct g)
    · refine Summable.of_norm_bounded (hsum.mul_left ‖liPairCoefficient h N t x.1 x.2‖) ?_
      intro m
      simp only [hT, ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := norm_quadraticCharacter_le_one m ((x.1 * x.2 : ℕ) : ℤ)
      have h0 := norm_nonneg (liPairCoefficient h N t x.1 x.2)
      have h1 := abs_nonneg (liMajorant ((m : ℝ) / X))
      nlinarith [mul_le_mul_of_nonneg_left this h1]
    · simp only [hT, ite_eq_right hc]
      exact summable_zero
  unfold smoothedLiMoment
  rw [Complex.ofReal_tsum, tsum_congr hm, Summable.tsum_finsetSum hTs, Finset.sum_product]
  unfold liZeroTerm liNonzeroTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n₁ hn₁
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n₂ hn₂
  rw [hI, Finset.mem_Icc] at hn₁ hn₂
  have hn0 : n₁ * n₂ ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  by_cases hc : Nat.Coprime (n₁ * n₂) (badProduct g)
  · simp only [hT, ite_eq_left hc]
    rw [tsum_mul_left]
    have hP := poisson_quadraticCharacter_liMajorant g hX hn0 hc
    rw [hP]
    by_cases hsq : IsSquare (n₁ * n₂)
    · rw [ite_eq_left hsq, ite_eq_left ⟨hc, hsq⟩]
      ring
    · rw [ite_eq_right hsq, ite_eq_right (fun h => hsq h.2)]
      ring
  · simp only [hT, ite_eq_right hc, ite_eq_right
      (fun h : Nat.Coprime (n₁ * n₂) (badProduct g) ∧ _ => hc h.1),
      tsum_zero]
    ring


end AnalyticRankExpDecay
