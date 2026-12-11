module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.Imprimitive
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.Pole

/-!
# Dirichlet-series identities for `R_g`, `F_g` and `G_g` on `Re w > 1`

The comparison of the Euler products of the Rankin–Selberg function
`R_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n)² n^{-w}` and of the imprimitive symmetric square
`F_g`. At `p ∤ q`, with `X = p^{-w}` and Satake parameters `αβ = 1`,
`∑ λ(p^j)² X^j = (1 + X)/((1 - α²X)(1 - X)(1 - β²X))` and
`∑ λ(p^{2j}) X^j = (1 + X)/((1 - α²X)(1 - β²X))`, so the local factors differ by `ζ_p(w)`; at
`p ∥ q`, `λ(p)² = 1/p` and both local series are `(1 - X/p)⁻¹`; at `p² ∣ q`, `λ(p) = 0` and both are
`1`. Hence `R_g(w) = ζ^{(q)}(w) F_g(w)`. The level-`4q` function satisfies
`G_g = twoFactor q · F_g`.
The Ramanujan–Petersson bound `|λ(n²)| ≤ d₃(n)` makes `F_g` bounded on every half-plane
`Re w ≥ σ₀ > 1`.

## Main results

* `rankinSelf_eq`: `R_g(w) = ζ^{(q)}(w) F_g(w)`.
* `symSqImp2_eq`: `G_g(w) = twoFactor q w · F_g(w)`.
* `symSqImp_bounded`: `F_g` is bounded on `Re w ≥ σ₀` for every `σ₀ > 1`.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### The coefficients `λ(n)²` -/

section Coeff

variable (g : HolomorphicNewform)

/-- `d₄ = ζ * d₃`, the quaternary divisor function. -/
private def d4 : ArithmeticFunction ℕ := ArithmeticFunction.zeta * ternaryDivisorFunction

private theorem d4_isMultiplicative : d4.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul ternaryDivisorFunction_isMultiplicative

private theorem d4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (k + 1) ^ 2 ≤ d4 (p ^ k) := by
  rw [d4, ← ArithmeticFunction.natCoe_nat ArithmeticFunction.zeta,
    ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simpa using ternaryDivisorFunction_prime_pow hp 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := ternaryDivisorFunction_prime_pow hp (k + 1)
    nlinarith

private theorem lseriesSummable_d4 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((d4 n : ℕ) : ℂ)) s := by
  have hz : LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) s :=
    by simpa using ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have h3 : LSeriesSummable
      (⇑((ternaryDivisorFunction : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s := by
    have he : (⇑((ternaryDivisorFunction : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) =
        fun n => ((ternaryDivisorFunction n : ℕ) : ℂ) :=
            funext fun _ => ArithmeticFunction.natCoe_apply
    rw [he]
    exact lseriesSummable_ternaryDivisorFunction hs
  have := ArithmeticFunction.LSeriesSummable_mul hz h3
  have h4 : ((d4 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        ((ternaryDivisorFunction : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
    rw [d4, ArithmeticFunction.natCoe_mul]
  rw [← h4] at this
  simpa using this

/-- `λ(n)² ≤ d₄(n)` (Deligne, through `abs_normalizedHeckeCoeff_prime_pow_le`). -/
private theorem sq_heckeEigenC_le (hRP : RamanujanPetersson) {n : ℕ} (hn : n ≠ 0) :
    normalizedHeckeCoeff g n ^ 2 ≤ (d4 n : ℝ) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hR : (d4 n : ℝ) = ∏ p ∈ n.primeFactors, (d4 (p ^ n.factorization p) : ℝ) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization d4 d4_isMultiplicative hn,
      Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [normalizedHeckeCoeff_eq_prod_primeFactors g hn1, ← Finset.prod_pow, hR]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun p hp => ?_)
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hb := abs_normalizedHeckeCoeff_prime_pow_le hRP g p hpp (n.factorization p)
  have hd : (((n.factorization p + 1) ^ 2 : ℕ) : ℝ) ≤ (d4 (p ^ n.factorization p) : ℝ) := by
    exact_mod_cast d4_prime_pow hpp (n.factorization p)
  push_cast at hd
  have h0 : 0 ≤ (n.factorization p : ℝ) + 1 := by positivity
  calc normalizedHeckeCoeff g (p ^ n.factorization p) ^ 2
      = |normalizedHeckeCoeff g (p ^ n.factorization p)| ^ 2 := (sq_abs _).symm
    _ ≤ ((n.factorization p : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ ≤ _ := hd

private theorem lseriesSummable_lamSqr (hRP : RamanujanPetersson) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => heckeEigenC g n ^ 2) s := by
  have hd := (lseriesSummable_d4 hs).norm
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hd).of_norm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ite_eq_right hn, ite_eq_right hn]
  gcongr
  rw [heckeEigenC, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (sq_nonneg _),
    Complex.norm_natCast]
  exact sq_heckeEigenC_le g hRP hn

private theorem heckeEigenC_zero : heckeEigenC g 0 = 0 := by
  simp [heckeEigenC, normalizedHeckeCoeff]

private theorem heckeEigenC_one : heckeEigenC g 1 = 1 := by
  simp [heckeEigenC, normalizedHeckeCoeff, g.normalized]

private theorem lamSqr_mul {m n : ℕ} (h : Nat.Coprime m n) :
    heckeEigenC g (m * n) ^ 2 = heckeEigenC g m ^ 2 * heckeEigenC g n ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [heckeEigenC_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [heckeEigenC_zero]
  simp only [heckeEigenC]
  rw [ofReal_normalizedHeckeCoeff_mul_of_coprime g hm hn h, mul_pow]


end Coeff

/-! ### Local factors -/

section Local

variable (g : HolomorphicNewform)

/-- At a good prime, `(1 - p^{-s}) ∑ λ(p^k)² p^{-ks} = ∑ λ(p^{2k}) p^{-ks}`. -/
private theorem tsum_lamSqr_good (hRP : RamanujanPetersson) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ level g) {s : ℂ} (hs : 1 < s.re) :
    (1 - (p : ℂ) ^ (-s)) * ∑' k, LSeries.term (fun n => heckeEigenC g n ^ 2) s (p ^ k) =
      ∑' k, LSeries.term (lamSq g) s (p ^ k) := by
  set x : ℂ := (p : ℂ) ^ (-s) with hx
  have hx2 := norm_prime_cpow_neg_lt_half hp hs
  set u : ℕ → ℂ := fun k => ((normalizedHeckeCoeff g (p ^ k) : ℝ) : ℂ) with hu
  have hterm : ∀ k, LSeries.term (fun n => heckeEigenC g n ^ 2) s (p ^ k) = u k ^ 2 * x ^ k := by
    intro k
    rw [term_prime_pow _ hp]
    rfl
  have hsum : Summable fun k => u k ^ 2 * x ^ k := by
    have hS := (lseriesSummable_lamSqr g hRP hs).comp_injective
      (Nat.pow_right_injective hp.two_le)
    refine hS.congr fun k => ?_
    simp only [Function.comp_apply]
    exact hterm k
  have h0 : u 0 = 1 := by simp [hu, normalizedHeckeCoeff, g.normalized]
  have h1 : u 1 = ((normalizedHeckeCoeff g p : ℝ) : ℂ) := by simp [hu]
  have hrec : ∀ k, u (k + 2) = ((normalizedHeckeCoeff g p : ℝ) : ℂ) * u (k + 1) - u k := by
    intro k
    have h := ofReal_normalizedHeckeCoeff_prime_mul g hp (Nat.one_le_pow (k + 1) p hp.pos)
    rw [ite_eq_right hpq, one_mul, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k))] at h
    have e1 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
    have e2 : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [e1, e2] at h
    simpa [hu] using h
  have key := local_rankin_tsum h0 h1 hrec hsum
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  rw [← satakeAlpha_add_satakeBeta_eq g p, rankin_cubic_eq hprod] at key
  have key2 := tsum_lamSq_good g hRP hp hpq hs
  rw [← hx] at key2
  obtain ⟨ha, hb⟩ := (hRP.norm_satake_le_one) g p hp
  have hx1 : ‖x‖ < 1 := by linarith
  have hA : 1 - satakeAlpha g p ^ 2 * x ≠ 0 :=
    AnalyticRankExpDecay.one_sub_mul_ne_zero_of_norm_le_one
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha) hx1
  have hB : 1 - satakeBeta g p ^ 2 * x ≠ 0 :=
    AnalyticRankExpDecay.one_sub_mul_ne_zero_of_norm_le_one
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) hx1
  simp_rw [hterm]
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  linear_combination key - key2

/-- At a bad prime, the local series of `λ(n)²` and of `λ(n²)` agree. -/
private theorem term_lamSqr_bad {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ level g) (s : ℂ) (k : ℕ) :
    LSeries.term (fun n => heckeEigenC g n ^ 2) s (p ^ k) = LSeries.term (lamSq g) s (p ^ k) := by
  rw [term_prime_pow _ hp, term_prime_pow _ hp]
  congr 1
  simp only [heckeEigenC, lamSq]
  rw [← pow_mul, lam_prime_pow_bad g hp hpq, lam_prime_pow_bad g hp hpq, ← pow_mul,
    mul_comm k 2]


end Local

theorem rankinSelf_eq (hRP : RamanujanPetersson) (g : HolomorphicNewform) {w : ℂ} (hw : 1 < w.re) :
    rankinSelf g w = zetaDel (level g) w * symSqImp g w := by
  have hA := EulerProduct.eulerProduct_hasProd (f := LSeries.term (fun n => heckeEigenC g n ^ 2) w)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, heckeEigenC_one]; simp)
    (fun {m n} h => AnalyticRankExpDecay.LSeries.term_mul_of_coprime (fun h' => lamSqr_mul g h') w h)
    (lseriesSummable_lamSqr g hRP hw).norm (LSeries.term_zero _ _)
  have hB := EulerProduct.eulerProduct_hasProd (f := LSeries.term (lamSq g) w)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, lamSq_one]; simp)
    (fun {m n} h => AnalyticRankExpDecay.LSeries.term_mul_of_coprime (fun h' => lamSq_mul g h') w h)
    (lseriesSummable_lamSq g hRP hw).norm (LSeries.term_zero _ _)
  have hζ := riemannZeta_eulerProduct_hasProd hw
  set x : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-w) with hx
  have hx1 : ∀ p : Nat.Primes, 1 - x p ≠ 0 := by
    intro p h
    have hlt := norm_prime_cpow_neg_lt_half p.2 hw
    rw [show ((p : ℕ) : ℂ) ^ (-w) = 1 by simp only [hx] at h; linear_combination -h,
      norm_one] at hlt
    norm_num at hlt
  set c : Nat.Primes → ℂ := fun p => if (p : ℕ) ∣ level g then 1 - x p else 1 with hc
  have hcp : HasProd c (∏ p ∈ badPrimeSet g, c p) :=
    hasProd_prod_of_ne_finset_one fun p hp => by
      simp only [hc]; rw [ite_eq_right (fun h => hp (mem_badPrimeSet.mpr h))]
  have hcprod : ∏ p ∈ badPrimeSet g, c p =
      ∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-w)) := by
    have hpt : ∀ p ∈ badPrimeSet g, c p = (fun n : ℕ => 1 - (n : ℂ) ^ (-w)) p := by
      intro p hp
      simp only [hc]
      rw [ite_eq_left (mem_badPrimeSet.mp hp)]
    rw [Finset.prod_congr rfl hpt, badPrimeSet]
    conv_rhs => rw [← Finset.filter_true_of_mem (p := Nat.Prime) (s := (level g).primeFactors)
      (fun n hn => Nat.prime_of_mem_primeFactors hn)]
    rw [← Finset.subtype_map, Finset.prod_map]
    rfl
  have htot := (hζ.mul hB).mul hcp
  have hpt : ∀ p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹ *
      (∑' e, LSeries.term (lamSq g) w ((p : ℕ) ^ e)) * c p =
      ∑' e, LSeries.term (fun n => heckeEigenC g n ^ 2) w ((p : ℕ) ^ e) := by
    intro p
    have h1 := hx1 p
    simp only [hx] at h1
    by_cases hpq : (p : ℕ) ∣ level g
    · simp only [hc, ite_eq_left hpq, hx]
      simp_rw [term_lamSqr_bad g p.2 hpq]
      field_simp
    · simp only [hc, ite_eq_right hpq, mul_one]
      rw [← tsum_lamSqr_good g hRP p.2 hpq hw]
      field_simp
  have hfun : (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹ *
      (∑' e, LSeries.term (lamSq g) w ((p : ℕ) ^ e)) * c p) =
      fun p : Nat.Primes => ∑' e, LSeries.term (fun n => heckeEigenC g n ^ 2) w ((p : ℕ) ^ e) :=
    funext hpt
  rw [hfun] at htot
  have heq := hA.unique htot
  rw [hcprod] at heq
  simp only [rankinSelf, zetaDel, symSqImp, LSeries]
  rw [heq, show (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) = lamSq g from rfl]
  ring

theorem symSqImp2_eq (g : HolomorphicNewform) (w : ℂ) :
    symSqImp2 g w = twoFactor (level g) w * symSqImp g w := by
  have hq : level g ≠ 0 := by have := g.one_le_q; simp only [level]; omega
  have hpf : (2 * level g).primeFactors = insert 2 (level g).primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hq, Nat.prime_two.primeFactors]
    rfl
  simp only [symSqImp2, symSqImp, twoFactor, hpf]
  by_cases h2 : 2 ∣ level g
  · have hmem : 2 ∈ (level g).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hq⟩
    rw [Finset.insert_eq_of_mem hmem, ite_eq_left h2, one_mul]
  · have hmem : 2 ∉ (level g).primeFactors := fun h => h2 (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.prod_insert hmem, ite_eq_right h2]
    have h4 : ((2 : ℕ) : ℂ) ^ (-(2 * w)) = (4 : ℂ) ^ (-w) := by
      rw [show -(2 * w) = ((2 : ℕ) : ℂ) * (-w) by push_cast; ring, Complex.cpow_nat_mul,
        show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by push_cast; norm_num,
        Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
      push_cast
      ring
    rw [h4]
    ring

/-- `‖L(f, s)‖ ≤ ∑ ‖f(n)‖ n^{-σ₀}` for `σ₀ ≤ Re s`. -/
private theorem norm_LSeries_le {f : ℕ → ℂ} {σ₀ : ℝ} (hf : LSeriesSummable f σ₀) {s : ℂ}
    (hs : σ₀ ≤ s.re) : ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f σ₀ n‖ := by
  have hs' : (σ₀ : ℂ).re ≤ s.re := by simpa using hs
  have hfs : LSeriesSummable f s := hf.of_re_le_re hs'
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hfs.norm
    _ ≤ ∑' n, ‖LSeries.term f σ₀ n‖ :=
        hfs.norm.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re f hs' n) hf.norm

theorem symSqImp_bounded (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∀ σ₀ : ℝ, 1 < σ₀ → ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, σ₀ ≤ w.re → ‖symSqImp g w‖ ≤ D := by
  intro σ₀ hσ₀
  have h1 : LSeriesSummable 1 ((2 * σ₀ : ℝ) : ℂ) := LSeriesSummable_one_iff.mpr (by simp; linarith)
  have h2 : LSeriesSummable (lamSq g) (σ₀ : ℂ) := lseriesSummable_lamSq g hRP (by simpa using hσ₀)
  set Z := ∑' n, ‖LSeries.term 1 ((2 * σ₀ : ℝ) : ℂ) n‖
  set B := ∑' n, ‖LSeries.term (lamSq g) (σ₀ : ℂ) n‖
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨Z * 2 ^ (level g).primeFactors.card * B, by positivity, fun w hw => ?_⟩
  have h2w : 2 * σ₀ ≤ (2 * w).re := by simp; linarith
  have hζ : ‖riemannZeta (2 * w)‖ ≤ Z := by
    rw [← LSeries_one_eq_riemannZeta (by linarith)]
    exact norm_LSeries_le h1 h2w
  have hP : ‖∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))‖ ≤
      2 ^ (level g).primeFactors.card := by
    refine (Finset.norm_prod_le _ _).trans ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := norm_prime_cpow_neg_lt_half hpp (s := 2 * w) (by simp; linarith)
    calc ‖1 - (p : ℂ) ^ (-(2 * w))‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-(2 * w))‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hL : ‖LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) w‖ ≤ B :=
    norm_LSeries_le h2 hw
  rw [symSqImp, norm_mul, norm_mul]
  gcongr


end AnalyticRankExpDecay.Shimura

end

end
