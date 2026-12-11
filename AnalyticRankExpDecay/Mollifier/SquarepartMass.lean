module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.LocalMasses
import AnalyticRankExpDecay.NumberTheory.Divisors.Basic
import AnalyticRankExpDecay.NumberTheory.Divisors.Bounds
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The square-part mass bound

The square-part mass `𝔅_H(v)` (`squarepartMass`) is a finite sum over pairs `(b, d)` whose summand
is multiplicative: for a finite set `P` of primes containing the prime factors of `v` and `b`, it
is the product over `p ∈ P` of the local summands `squarepartLocalSummand` at the valuations
`(v_p(b), v_p(d))`. Encoding `(b, d)` by these valuations bounds `𝔅_H(v)` by the product of the
local masses `squarepartLocalMass`, which `squarepartLocalMass_active` and
`squarepartLocalMass_inactive` bound prime by prime; the inactive primes `p ≤ √(2H)` cost
`(1 + log 2H)^{4096}` by Mertens' theorem.

## Main results

* `squarepartMass_le`: `𝔅_H(v) ≪ v^{-1/2} d_{4096}(v) (1 + log 2H)^{4096}` for `H ≥ 1`, `v` odd.
* `divisorFunction_summatory_le`: `∑_{n ≤ Y} d_h(n) n^{-1/2} ≤ 2 √Y (1 + log Y)^{h-1}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- For `Y ≥ 1` and an integer `h ≥ 1`,
`∑_{n ≤ Y} d_h(n) n^{-1/2} ≤ 2 √Y (1 + log Y)^{h-1}`. -/
theorem divisorFunction_summatory_le (Y : ℝ) (h : ℕ) (hY : 1 ≤ Y) (hh : 1 ≤ h) :
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (divisorFunction h n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * Real.sqrt Y * (1 + Real.log Y) ^ (h - 1) := by
  simpa [divisorFunction_eq_T] using sum_divisorT_inv_sqrt_le h hh Y hY

private lemma mem_primeFactors_iff_factorization_ne_zero {n p : ℕ} :
    p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

/-- `(∏_{p ∈ s} p).factorization q = [q ∈ s]` for a finset of primes. -/
private lemma factorization_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (q : ℕ) :
    (∏ p ∈ s, p).factorization q = if q ∈ s then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hp => (hs p hp).ne_zero), Finsupp.finsetSum_apply]
  have h : ∀ p ∈ s, p.factorization q = if p = q then 1 else 0 := fun p hp => by
    rw [(hs p hp).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

private lemma prod_primes_ne_zero {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : ∏ p ∈ s, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

private lemma primeFactors_subset_of {n : ℕ} {P : Finset ℕ}
    (h : ∀ q, n.factorization q ≠ 0 → q ∈ P) : n.primeFactors ⊆ P := fun q hq =>
  h q (mem_primeFactors_iff_factorization_ne_zero.mp hq)

/-- `n = ∏_{p ∈ P} p^{v_p(n)}` when every prime factor of `n ≠ 0` lies in `P`. -/
private lemma natCast_eq_prod_pow_factorization {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : n.primeFactors ⊆ P) : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  push_cast
  exact Finset.prod_subset hP fun p _ hp => by
    rw [factorization_eq_zero_of_notMem hp, pow_zero]

/-- A multiplicative function is the product of its values at the prime-power parts. -/
private lemma isMultiplicative_eq_prod {f : ArithmeticFunction ℕ} (hf : f.IsMultiplicative)
    {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    f n = ∏ p ∈ P, f (p ^ n.factorization p) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_subset hP fun p _ hp => by
    rw [factorization_eq_zero_of_notMem hp, pow_zero, hf.map_one]

private lemma divisorFunction_isMultiplicative (h : ℕ) :
    (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

private lemma divisorFunction_eq_prod (h : ℕ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : n.primeFactors ⊆ P) :
    (divisorFunction h n : ℝ) = ∏ p ∈ P, (divisorFunction h (p ^ n.factorization p) : ℝ) := by
  simp only [divisorFunction_eq_T, divisorFunctionT_eq_zeta_pow]
  rw [isMultiplicative_eq_prod (divisorFunction_isMultiplicative h) hn hP, Nat.cast_prod]

private lemma rpow_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma le_zeta_pow (h n : ℕ) (hn : 2 ≤ n) :
    h ≤ (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ) n := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply]
    have h1 : ((1 : ℕ), n) ∈ n.divisorsAntidiagonal := by
      simp only [Nat.mem_divisorsAntidiagonal]; omega
    have h2 : (n, (1 : ℕ)) ∈ n.divisorsAntidiagonal := by
      simp only [Nat.mem_divisorsAntidiagonal]; omega
    have hne : ((1 : ℕ), n) ≠ (n, 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have hs := Finset.add_le_sum (f := fun x : ℕ × ℕ => ArithmeticFunction.zeta x.1 *
      (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ) x.2) (fun _ _ => Nat.zero_le _) h1 h2 hne
    have hz1 : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) 1 = 1 := by
      rw [ArithmeticFunction.zeta_apply_ne one_ne_zero]
    have hzn : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) n = 1 := by
      rw [ArithmeticFunction.zeta_apply_ne (by omega)]
    have hp1 : (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ) 1 = 1 :=
      (divisorFunction_isMultiplicative h).map_one
    simp only [hz1, hzn, hp1, one_mul, mul_one] at hs
    omega

/-- `d_h(n) ≥ h` for `n ≥ 2`. -/
private lemma le_divisorFunction (h n : ℕ) (hn : 2 ≤ n) : h ≤ divisorFunction h n := by
  rw [divisorFunction_eq_T, divisorFunctionT_eq_zeta_pow]
  exact le_zeta_pow h n hn

/-- The facts about a pair `(b, d)` in the square-part index used below. -/
private lemma mem_squarepartIndex {H : ℝ} {v : ℕ} {x : ℕ × ℕ} (hx : x ∈ squarepartIndex H v) :
    (1 ≤ x.1 ∧ x.1 ≤ ⌊Real.sqrt (2 * H)⌋₊ ∧ Odd x.1 ∧
      ∀ p ∈ v.primeFactors, ¬ p ∣ x.1 → v.factorization p ≤ 1) ∧
      x.2 ∈ (natRadical x.1).divisors ∧ v ∣ outsideSquarepartRadical v x.1 * x.2 * x.1 ^ 2 := by
  classical
  unfold squarepartIndex at hx
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨b, d⟩, ⟨⟨⟨hb1, hb2⟩, hbo, hadm⟩, hd, hvd⟩, rfl⟩ := hx
  exact ⟨⟨hb1, hb2, hbo, hadm⟩, hd, hvd⟩

private lemma natRadical_factorization (b q : ℕ) :
    (natRadical b).factorization q = if q ∈ b.primeFactors then 1 else 0 :=
  factorization_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp) q

private lemma natRadical_ne_zero (b : ℕ) : natRadical b ≠ 0 :=
  prod_primes_ne_zero fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma factorization_le_one_of_dvd_natRadical {b d : ℕ} (hd : d ∣ natRadical b) (q : ℕ) :
    d.factorization q ≤ (natRadical b).factorization q := by
  have hd0 : d ≠ 0 := fun h => natRadical_ne_zero b (by rw [h] at hd; exact zero_dvd_iff.mp hd)
  exact (Nat.factorization_le_iff_dvd hd0 (natRadical_ne_zero b)).mpr hd q

/-- **Factorization of the square-part summand.** For `(b, d)` in the index and a finite set `P`
of primes containing the prime factors of `v` and `b`, the summand of `𝔅_H(v)` is the product
over `p ∈ P` of the local summands at the valuations `(v_p(b), v_p(d))`. -/
private lemma squarepart_summand_eq {v b d : ℕ} (hv0 : v ≠ 0) (hb0 : b ≠ 0)
    (hadm : ∀ p ∈ v.primeFactors, ¬ p ∣ b → v.factorization p ≤ 1)
    (hd : d ∈ (natRadical b).divisors) (hvd : v ∣ outsideSquarepartRadical v b * d * b ^ 2)
    {P : Finset ℕ} (hPp : ∀ p ∈ P, p.Prime) (hbP : b.primeFactors ⊆ P)
    (hvP : v.primeFactors ⊆ P) :
    ((natRadical b / d : ℕ) : ℝ) *
        (divisorFunction 4 (outsideSquarepartRadical v b * d * b ^ 2 / v) : ℝ) *
        (72 : ℝ) ^ (v * b).primeFactors.card /
        ((b : ℝ) ^ 2 * Real.sqrt ((outsideSquarepartRadical v b * d : ℕ) : ℝ)) =
      ∏ p ∈ P, squarepartLocalSummand p (v.factorization p) (b.factorization p)
        (d.factorization p) := by
  classical
  set a₀ := outsideSquarepartRadical v b with ha₀def
  set rb := natRadical b with hrbdef
  have hrb0 : rb ≠ 0 := natRadical_ne_zero b
  have hdrb : d ∣ rb := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have ha₀s : ∀ p ∈ v.primeFactors.filter (fun p => ¬ p ∣ b), p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have ha₀0 : a₀ ≠ 0 := prod_primes_ne_zero ha₀s
  have hdle : ∀ q, d.factorization q ≤ rb.factorization q :=
    factorization_le_one_of_dvd_natRadical hdrb
  -- per-prime facts
  have hpfb : ∀ p, p.Prime → (p ∈ b.primeFactors ↔ 1 ≤ b.factorization p) := fun p _ => by
    rw [mem_primeFactors_iff_factorization_ne_zero]; omega
  have hpfv : ∀ p, p.Prime → (p ∈ v.primeFactors ↔ 0 < v.factorization p) := fun p _ => by
    rw [mem_primeFactors_iff_factorization_ne_zero]; omega
  have hdvdb : ∀ p, p.Prime → (p ∣ b ↔ 1 ≤ b.factorization p) := fun p hp => by
    rw [← hpfb p hp, Nat.mem_primeFactors]; tauto
  have hrbf : ∀ p, p.Prime → rb.factorization p = if 1 ≤ b.factorization p then 1 else 0 :=
    fun p hp => by
      rw [hrbdef, natRadical_factorization]
      by_cases h : 1 ≤ b.factorization p
      · rw [ite_eq_left ((hpfb p hp).mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ((hpfb p hp).mp h')), ite_eq_right h]
  have ha₀f : ∀ p, p.Prime → a₀.factorization p =
      if 0 < v.factorization p ∧ b.factorization p = 0 then 1 else 0 := fun p hp => by
    rw [ha₀def, outsideSquarepartRadical, factorization_prod_primes ha₀s]
    have e : (p ∈ v.primeFactors.filter (fun p => ¬ p ∣ b)) ↔
        (0 < v.factorization p ∧ b.factorization p = 0) := by
      rw [Finset.mem_filter, hpfv p hp, hdvdb p hp]; omega
    by_cases h : 0 < v.factorization p ∧ b.factorization p = 0
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]
  -- the multiplicands
  have hM0 : a₀ * d * b ^ 2 ≠ 0 := by positivity
  have hMf : ∀ q, (a₀ * d * b ^ 2).factorization q =
      a₀.factorization q + d.factorization q + 2 * b.factorization q := fun q => by
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul ha₀0 hd0,
      Nat.factorization_pow]
    simp
  have hvM : v.factorization ≤ (a₀ * d * b ^ 2).factorization :=
    (Nat.factorization_le_iff_dvd hv0 hM0).mpr hvd
  set qq := a₀ * d * b ^ 2 / v with hqqdef
  have hqq0 : qq ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hvd
    rw [← hqqdef, h, zero_mul] at this
    exact hM0 this.symm
  have hqqf : ∀ q, qq.factorization q =
      a₀.factorization q + d.factorization q + 2 * b.factorization q - v.factorization q :=
    fun q => by rw [hqqdef, Nat.factorization_div hvd, Finsupp.tsub_apply, hMf]
  have hn10 : rb / d ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hdrb
    rw [h, zero_mul] at this
    exact hrb0 this.symm
  have hn1f : ∀ q, (rb / d).factorization q = rb.factorization q - d.factorization q :=
    fun q => by rw [Nat.factorization_div hdrb, Finsupp.tsub_apply]
  have had0 : a₀ * d ≠ 0 := mul_ne_zero ha₀0 hd0
  have hadf : ∀ q, (a₀ * d).factorization q = a₀.factorization q + d.factorization q :=
    fun q => by rw [Nat.factorization_mul ha₀0 hd0]; rfl
  -- prime supports
  have hinP : ∀ q, (q ∈ v.primeFactors ∨ q ∈ b.primeFactors) → q ∈ P := fun q hq =>
    hq.elim (fun h => hvP h) (fun h => hbP h)
  have hrbP : ∀ q, rb.factorization q ≠ 0 → q ∈ b.primeFactors := fun q hq => by
    by_contra h
    rw [hrbdef, natRadical_factorization, ite_eq_right h] at hq
    exact hq rfl
  have ha₀P : ∀ q, a₀.factorization q ≠ 0 → q ∈ v.primeFactors := fun q hq => by
    by_contra h
    rw [ha₀def, outsideSquarepartRadical, factorization_prod_primes ha₀s,
      ite_eq_right (fun h' => h (Finset.mem_filter.mp h').1)] at hq
    exact hq rfl
  have hdP : ∀ q, d.factorization q ≠ 0 → q ∈ b.primeFactors := fun q hq =>
    hrbP q (by have := hdle q; omega)
  have hbP' : ∀ q, b.factorization q ≠ 0 → q ∈ b.primeFactors := fun q hq =>
    mem_primeFactors_iff_factorization_ne_zero.mpr hq
  -- the five product representations
  have e1 : ((rb / d : ℕ) : ℝ) = ∏ p ∈ P,
      (p : ℝ) ^ ((if 1 ≤ b.factorization p then 1 else 0) - d.factorization p) := by
    rw [natCast_eq_prod_pow_factorization hn10 (primeFactors_subset_of fun q hq => by
      rw [hn1f] at hq
      have h0 : rb.factorization q ≠ 0 := fun h0 => hq (by rw [h0, Nat.zero_sub])
      exact hinP q (Or.inr (hrbP q h0)))]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hn1f, hrbf p (hPp p hp)]
  have e2 : (divisorFunction 4 qq : ℝ) = ∏ p ∈ P, (divisorFunction 4 (p ^
      ((if 0 < v.factorization p ∧ b.factorization p = 0 then 1 else 0) + d.factorization p +
        2 * b.factorization p - v.factorization p)) : ℝ) := by
    rw [divisorFunction_eq_prod 4 hqq0 (primeFactors_subset_of fun q hq => by
      rw [hqqf] at hq
      by_cases h1 : a₀.factorization q = 0
      · by_cases h2 : d.factorization q = 0
        · exact hinP q (Or.inr (hbP' q (by omega)))
        · exact hinP q (Or.inr (hdP q h2))
      · exact hinP q (Or.inl (ha₀P q h1)))]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hqqf, ha₀f p (hPp p hp)]
  have e3 : (72 : ℝ) ^ (v * b).primeFactors.card = ∏ p ∈ P,
      (if 0 < v.factorization p ∨ 1 ≤ b.factorization p then (72 : ℝ) else 1) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext p
    rw [Finset.mem_filter, Nat.primeFactors_mul hv0 hb0, Finset.mem_union]
    constructor
    · intro h
      have hp : p.Prime := by
        rcases h with h | h <;> exact Nat.prime_of_mem_primeFactors h
      exact ⟨hinP p h, h.imp (hpfv p hp).mp (hpfb p hp).mp⟩
    · rintro ⟨hp, h⟩
      exact h.imp (hpfv p (hPp p hp)).mpr (hpfb p (hPp p hp)).mpr
  have e4 : (b : ℝ) ^ 2 = ∏ p ∈ P, (p : ℝ) ^ (2 * b.factorization p) := by
    rw [natCast_eq_prod_pow_factorization hb0 hbP, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have e5 : Real.sqrt ((a₀ * d : ℕ) : ℝ) = ∏ p ∈ P, Real.sqrt ((p : ℝ) ^
      ((if 0 < v.factorization p ∧ b.factorization p = 0 then 1 else 0) + d.factorization p)) := by
    rw [natCast_eq_prod_pow_factorization had0 (primeFactors_subset_of fun q hq => by
      rw [hadf] at hq
      by_cases h1 : a₀.factorization q = 0
      · exact hinP q (Or.inr (hdP q (by omega)))
      · exact hinP q (Or.inl (ha₀P q h1))), Real.sqrt_prod _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hadf, ha₀f p (hPp p hp)]
  rw [e1, e2, e3, e4, e5, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := hPp p hp
  simp only [squarepartLocalSummand]
  have hr := hvM p
  rw [hMf, ha₀f p hpp] at hr
  have hel := hdle p
  rw [hrbf p hpp] at hel
  have hadmp : b.factorization p = 0 → v.factorization p ≤ 1 := fun hj => by
    by_cases hr0 : v.factorization p = 0
    · omega
    · exact hadm p ((hpfv p hpp).mpr (by omega)) (fun h => by
        have := (hdvdb p hpp).mp h; omega)
  have hcond : d.factorization p ≤ 1 ∧ (d.factorization p = 1 → 1 ≤ b.factorization p) ∧
      (b.factorization p = 0 → v.factorization p ≤ 1) ∧
      v.factorization p ≤ (if 0 < v.factorization p ∧ b.factorization p = 0 then 1 else 0) +
        d.factorization p + 2 * b.factorization p :=
    ⟨by split_ifs at hel <;> omega, fun he => by split_ifs at hel <;> omega, hadmp, hr⟩
  rw [ite_eq_left hcond]

/-- For `H ≥ 1` and an odd positive integer `v`,
`𝔅_H(v) ≪ v^{-1/2} d_{4096}(v) (1 + log (2H))^{4096}` with an absolute implied constant. -/
theorem squarepartMass_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ) (v : ℕ), 1 ≤ H → Odd v →
      squarepartMass H v ≤
        C * (v : ℝ) ^ (-(1 / 2 : ℝ)) * (divisorFunction 4096 v : ℝ) *
          (1 + Real.log (2 * H)) ^ 4096 := by
  classical
  obtain ⟨CM, hCM, hmert⟩ := mertens_prime_harmonic
  refine ⟨Real.exp (4096 * CM), (Real.exp_pos _).le, ?_⟩
  intro H v hH hv
  have h2H : 1 ≤ 2 * H := by linarith
  have hlog0 : 0 ≤ Real.log (2 * H) := Real.log_nonneg h2H
  generalize hLg : 1 + Real.log (2 * H) = Lg
  have hLg1 : 1 ≤ Lg := by rw [← hLg]; linarith
  have hv0 : v ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hv
  set N := ⌊Real.sqrt (2 * H)⌋₊ with hN
  set P : Finset ℕ := (((Finset.Iic N).filter Nat.Prime) ∪ v.primeFactors).erase 2 with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp (Finset.mem_erase.mp hp).2 with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact Nat.prime_of_mem_primeFactors h
  have hP2 : ∀ p ∈ P, p ≠ 2 := fun p hp => (Finset.mem_erase.mp hp).1
  have hodd_ne : ∀ {n : ℕ}, Odd n → ∀ p ∈ n.primeFactors, p ≠ 2 := fun hn p hp h2 => by
    subst h2
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hvP : v.primeFactors ⊆ P := fun p hp =>
    Finset.mem_erase.mpr ⟨hodd_ne hv p hp, Finset.mem_union_right _ hp⟩
  -- the local masses: summability and bounds
  have hloc : ∀ p ∈ P, Summable (fun x : ℕ × ℕ =>
        squarepartLocalSummand p (v.factorization p) x.1 x.2) ∧
      squarepartLocalMass p v ≤ (if p ∣ v then 4096 * (p : ℝ) ^ (-(v.factorization p : ℝ) / 2)
        else 1 + 4096 / (p : ℝ)) := by
    intro p hp
    by_cases hpv : p ∣ v
    · rw [ite_eq_left hpv]
      exact squarepartLocalMass_active v p (v.factorization p) (hPp p hp) (hP2 p hp)
        ((hPp p hp).factorization_pos_of_dvd hv0 hpv) (Nat.ordProj_dvd v p)
        (Nat.pow_succ_factorization_not_dvd hv0 (hPp p hp))
    · rw [ite_eq_right hpv]
      exact squarepartLocalMass_inactive v p (hPp p hp) (hP2 p hp) hpv
  have hnn : ∀ (p : ℕ) (x : ℕ × ℕ), 0 ≤ squarepartLocalSummand p (v.factorization p) x.1 x.2 :=
    fun p x =>
    squarepartLocalSummand_nonneg _ _ _ _
  -- The mass is at most the product of the local masses
  have hA : squarepartMass H v ≤ ∏ p ∈ P, squarepartLocalMass p v := by
    set B : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range 2
    let φ : ℕ × ℕ → (P → ℕ × ℕ) := fun x p => (x.1.factorization p, x.2.factorization p)
    have hbP : ∀ x ∈ squarepartIndex H v, x.1.primeFactors ⊆ P := fun x hx p hp => by
      obtain ⟨⟨hb1, hb2, hbo, -⟩, -, -⟩ := mem_squarepartIndex hx
      refine Finset.mem_erase.mpr ⟨hodd_ne hbo p hp, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, Nat.prime_of_mem_primeFactors hp⟩
      exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hb2
    have hdP : ∀ x ∈ squarepartIndex H v, x.2.primeFactors ⊆ P := fun x hx p hp => by
      obtain ⟨-, hd, -⟩ := mem_squarepartIndex hx
      apply hbP x hx
      have h1 := factorization_le_one_of_dvd_natRadical (Nat.dvd_of_mem_divisors hd) p
      rw [natRadical_factorization] at h1
      have h2 := mem_primeFactors_iff_factorization_ne_zero.mp hp
      by_contra h3
      rw [ite_eq_right h3] at h1
      omega
    have hsum : squarepartMass H v = ∑ x ∈ squarepartIndex H v,
        ∏ p : P, squarepartLocalSummand p (v.factorization p) (φ x p).1 (φ x p).2 := by
      unfold squarepartMass
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨⟨hb1, -, -, hadm⟩, hd, hvd⟩ := mem_squarepartIndex hx
      rw [squarepart_summand_eq hv0 (by omega) hadm hd hvd hPp (hbP x hx) hvP]
      exact (Finset.prod_coe_sort P _).symm
    have hinj : Set.InjOn φ (squarepartIndex H v : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      obtain ⟨⟨hx1, -, -, -⟩, hxd, -⟩ := mem_squarepartIndex hx
      obtain ⟨⟨hy1, -, -, -⟩, hyd, -⟩ := mem_squarepartIndex hy
      have hcomp : ∀ p ∈ P, x.1.factorization p = y.1.factorization p ∧
          x.2.factorization p = y.2.factorization p := fun p hp => by
        have := congrFun hxy ⟨p, hp⟩
        simp only [φ, Prod.mk.injEq] at this
        exact this
      have key : ∀ (f : ℕ × ℕ → ℕ), (∀ z ∈ squarepartIndex H v, (f z).primeFactors ⊆ P) →
          (∀ p ∈ P, (f x).factorization p = (f y).factorization p) →
          ∀ p, (f x).factorization p = (f y).factorization p := by
        intro f hf hfP p
        by_cases hp : p ∈ P
        · exact hfP p hp
        · rw [factorization_eq_zero_of_notMem (fun h => hp (hf x hx h)),
            factorization_eq_zero_of_notMem (fun h => hp (hf y hy h))]
      refine Prod.ext ?_ ?_
      · exact Nat.eq_of_factorization_eq (by omega) (by omega)
          (key Prod.fst hbP (fun p hp => (hcomp p hp).1))
      · exact Nat.eq_of_factorization_eq (Nat.ne_of_gt (Nat.pos_of_mem_divisors hxd))
          (Nat.ne_of_gt (Nat.pos_of_mem_divisors hyd))
          (key Prod.snd hdP (fun p hp => (hcomp p hp).2))
    have hmaps : ∀ x ∈ squarepartIndex H v, φ x ∈ Fintype.piFinset (fun _ : P => B) := by
      intro x hx
      obtain ⟨⟨hb1, hb2, -, -⟩, hd, -⟩ := mem_squarepartIndex hx
      rw [Fintype.mem_piFinset]
      intro p
      simp only [φ, B, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := Nat.factorization_lt (n := x.1) (p : ℕ) (by omega)
        omega
      · have h1 := factorization_le_one_of_dvd_natRadical (Nat.dvd_of_mem_divisors hd) p
        rw [natRadical_factorization] at h1
        split_ifs at h1 <;> omega
    calc squarepartMass H v
        = ∑ x ∈ squarepartIndex H v,
            ∏ p : P, squarepartLocalSummand p (v.factorization p) (φ x p).1 (φ x p).2 := hsum
      _ = ∑ y ∈ (squarepartIndex H v).image φ,
            ∏ p : P, squarepartLocalSummand p (v.factorization p) (y p).1 (y p).2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : P => B),
            ∏ p : P, squarepartLocalSummand p (v.factorization p) (y p).1 (y p).2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ =>
            Finset.prod_nonneg fun p _ => hnn _ _
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact hmaps x hx
      _ = ∏ p : P, ∑ x ∈ B, squarepartLocalSummand p (v.factorization p) x.1 x.2 :=
          (Finset.prod_univ_sum (fun _ : P => B)
            (fun p x => squarepartLocalSummand p (v.factorization p) x.1 x.2)).symm
      _ ≤ ∏ p : P, squarepartLocalMass p v := by
          refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun x _ => hnn _ _)
            fun p _ => ?_
          exact (hloc p p.prop).1.sum_le_tsum B (fun x _ => hnn _ _)
      _ = ∏ p ∈ P, squarepartLocalMass p v :=
          Finset.prod_coe_sort P (fun p => squarepartLocalMass p v)
  -- The local bounds.
  have hB : ∏ p ∈ P, squarepartLocalMass p v ≤ ∏ p ∈ P,
      (if p ∣ v then 4096 * (p : ℝ) ^ (-(v.factorization p : ℝ) / 2)
        else 1 + 4096 / (p : ℝ)) :=
    Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun x => hnn _ _) fun p hp => (hloc p hp).2
  rw [Finset.prod_ite] at hB
  have hPv : P.filter (fun p => p ∣ v) = v.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpv⟩
      exact Nat.mem_primeFactors.mpr ⟨hPp p hp, hpv, hv0⟩
    · intro hp
      exact ⟨hvP hp, Nat.dvd_of_mem_primeFactors hp⟩
  rw [hPv] at hB
  -- The active primes.
  have hC1 : ∏ p ∈ v.primeFactors, 4096 * (p : ℝ) ^ (-(v.factorization p : ℝ) / 2) ≤
      (divisorFunction 4096 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.prod_mul_distrib, divisorFunction_eq_prod 4096 hv0 (subset_refl _)]
    have hv' : (v : ℝ) ^ (-(1 / 2 : ℝ)) =
        ∏ p ∈ v.primeFactors, (p : ℝ) ^ (-(v.factorization p : ℝ) / 2) := by
      rw [natCast_eq_prod_pow_factorization hv0 (subset_refl _),
        rpow_prod_eq _ _ (fun p _ => by positivity)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hv']
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => by positivity)
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    have hp := Nat.prime_of_mem_primeFactors hp
    have h2 : 2 ≤ p ^ v.factorization p := by
      have h1 := hp.factorization_pos_of_dvd hv0 (Nat.dvd_of_mem_primeFactors ‹_›)
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ v.factorization p := Nat.pow_le_pow_right hp.pos h1
    exact_mod_cast le_divisorFunction 4096 _ h2
  -- The inactive primes.
  have hD : ∏ p ∈ P.filter (fun p => ¬ p ∣ v), (1 + 4096 / (p : ℝ)) ≤
      Real.exp (4096 * CM) * Lg ^ 4096 := by
    set T := (Finset.Iic N).filter Nat.Prime
    have hsub : P.filter (fun p => ¬ p ∣ v) ⊆ T := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hp.1).2 with h | h
      · exact h
      · exact absurd (Nat.dvd_of_mem_primeFactors h) hp.2
    have h1 : ∏ p ∈ P.filter (fun p => ¬ p ∣ v), (1 + 4096 / (p : ℝ)) ≤
        Real.exp (∑ p ∈ T, 4096 / (p : ℝ)) := by
      calc ∏ p ∈ P.filter (fun p => ¬ p ∣ v), (1 + 4096 / (p : ℝ))
          ≤ ∏ p ∈ P.filter (fun p => ¬ p ∣ v), Real.exp (4096 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
              rw [add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp (∑ p ∈ P.filter (fun p => ¬ p ∣ v), 4096 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑ p ∈ T, 4096 / (p : ℝ)) :=
            Real.exp_le_exp.mpr
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity)
    have hE1 : 1 ≤ Real.exp (4096 * CM) := Real.one_le_exp (by positivity)
    have hP1 : 1 ≤ Lg ^ 4096 := one_le_pow₀ hLg1
    refine h1.trans ?_
    by_cases hN2 : 2 ≤ N
    · have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hm := hmert N hNr
      rw [Nat.floor_natCast] at hm
      have hsumT : ∑ p ∈ T, 4096 / (p : ℝ) = 4096 * ∑ p ∈ T, (1 : ℝ) / p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
      have hsqrt : Real.sqrt (2 * H) ≤ 2 * H := by
        have := Real.sqrt_le_sqrt h2H
        rw [Real.sqrt_one] at this
        nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 2 * H)]
      have hNle : (N : ℝ) ≤ 2 * H := (Nat.floor_le (Real.sqrt_nonneg _)).trans hsqrt
      have hlogle : Real.log N ≤ Lg := by
        have := Real.log_le_log (by linarith) hNle
        rw [← hLg]
        linarith
      rw [hsumT]
      calc Real.exp (4096 * ∑ p ∈ T, (1 : ℝ) / p)
          ≤ Real.exp (4096 * (Real.log (Real.log N) + CM)) := by
            gcongr
            linarith [(abs_le.mp hm).2]
        _ = Real.exp (4096 * CM) * Real.log N ^ 4096 := by
            rw [mul_add, Real.exp_add, mul_comm (Real.exp _)]
            congr 1
            rw [show (4096 : ℝ) = ((4096 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
              Real.exp_log hlogN]
        _ ≤ Real.exp (4096 * CM) * Lg ^ 4096 := by
            gcongr
    · have hT : T = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_Iic] at hp
        have := hp.2.two_le
        omega
      rw [hT, Finset.sum_empty, Real.exp_zero]
      exact one_le_mul_of_one_le_of_one_le hE1 hP1
  -- assembly
  have hnnA : 0 ≤ ∏ p ∈ v.primeFactors, 4096 * (p : ℝ) ^ (-(v.factorization p : ℝ) / 2) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hnnI : 0 ≤ ∏ p ∈ P.filter (fun p => ¬ p ∣ v), (1 + 4096 / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  calc squarepartMass H v ≤ _ := hA.trans hB
    _ ≤ ((divisorFunction 4096 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) *
        (Real.exp (4096 * CM) * Lg ^ 4096) :=
        mul_le_mul hC1 hD hnnI (by positivity)
    _ = _ := by ring

end AnalyticRankExpDecay

end
