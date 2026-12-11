module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.Analysis.Complex.InfiniteProduct
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Quadratic.GaussSums
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleEulerProduct
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.GoodEuler
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorBound
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.SymmetricSquare.EulerProduct
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Tactic.Lemma

/-!
# The Gauss–Euler factorization

For `h ∈ ℋ_g`, a signed squarefree `k₁ ≠ 0` and `a ≥ 1`, the Gauss–Euler series
`Z_h(α,β,γ;k₁,a)` is a sum over triples `(n₁, n₂, k₂)` of Hecke eigenvalues of `h`, the quadratic
character of `Δ(k₁)` and normalized quadratic Gauss sums. Its terms are multiplicative on coprime
triples and absolutely summable for `Re α, Re β > 1`, `Re γ > 1/2`, so it is the Euler product of
its local sums (`hasProd_tsum_triple_of_multiplicative`). At a good prime the local sum is the
product of two local factors of `L(s, h ⊗ χ_{Δ(k₁)})` and a factor of the residual; at a bad prime
it is `(1 - p^{-2γ})⁻¹`. Comparing Euler products gives the factorization
`Z_h = L^{(S_g)}(1/2+α) L^{(S_g)}(1/2+β) Y_h`. We also bound the exact
zero-frequency term and prove the four-copy property of the separation cutoff `V_*`.

## Main results

* `gaussEulerSeries_eq_mul_residual`: the Gauss–Euler factorization.
* `liSeparationCutoff_eq_one`: `V_*(nR/N) = 1` whenever `G(r/R) G(rn/N) ≠ 0`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The zero-frequency term: bounds for the continued square-pair series -/

/-! ### Quadratic characters and Gauss sums -/

/-- The normalized quadratic Gauss sum `G_k(m)` has norm at most `2m`. -/
lemma norm_quadraticGauss_le_two_mul (k : ℤ) (m : ℕ) :
    ‖quadraticGauss k m‖ ≤ 2 * m := by
  unfold quadraticGauss
  rw [norm_mul]
  have hI1 : ‖(1 - Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp; norm_num
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]; linarith
  have hI2 : ‖(1 + Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp; norm_num
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]; linarith
  have h1 : ‖gaussNormalizer m‖ ≤ 2 := by
    unfold gaussNormalizer
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := norm_quadraticCharacter_le_one (-1) (m : ℤ)
    nlinarith [norm_nonneg (quadraticCharacter (-1) (m : ℤ)), norm_nonneg ((1 + Complex.I) / 2)]
  have h2 : ‖quadraticGaussTau k m‖ ≤ m := by
    unfold quadraticGaussTau
    refine (norm_sum_le _ _).trans ?_
    have : ∀ b ∈ Finset.range m, ‖quadraticCharacter (b : ℤ) (m : ℤ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ))‖ ≤ 1 := by
      intro b _
      rw [norm_mul]
      have he : (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ)) =
          ((2 * Real.pi * b * k / m : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [he, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_quadraticCharacter_le_one _ _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  calc ‖gaussNormalizer m‖ * ‖quadraticGaussTau k m‖ ≤ 2 * m :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)

private lemma prime_dvd_ne_two_of_mem_support {m p : ℕ} (hm : Odd m) (hp : p ∈
    m.factorization.support) :
    p.Prime ∧ p ∣ m ∧ p ≠ 2 := by
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  refine ⟨hpp, hpm, ?_⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)

private lemma quadraticCharacter_mul_sq_of_coprime {b : ℤ} {u m : ℕ} (hm : Odd m)
    (hu : Nat.Coprime u m) :
    quadraticCharacter (b * (u : ℤ) ^ 2) (m : ℤ) = quadraticCharacter b m := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  have hneg : ¬ ((m : ℤ) < 0) := by omega
  unfold quadraticCharacter
  rw [ite_eq_right hm0, ite_eq_right hm0, ite_eq_right (fun h => hneg h.1),
      ite_eq_right (fun h => hneg h.1)]
  congr 1
  apply Finsupp.prod_congr
  intro p hp
  rw [Int.natAbs_natCast] at hp
  obtain ⟨hpp, hpm, hp2⟩ := prime_dvd_ne_two_of_mem_support hm hp
  have hpu : ¬ (p : ℤ) ∣ (u : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro h
    have := Nat.dvd_gcd h hpm
    rw [hu.gcd_eq_one] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
  rw [kroneckerLocal_mul_sq hpp hp2 hpu]

private lemma quadraticCharacter_congr_of_modEq {b b' : ℤ} {m : ℕ} (hm : Odd m)
    (h : b ≡ b' [ZMOD m]) : quadraticCharacter b m = quadraticCharacter b' m := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  have hneg : ¬ ((m : ℤ) < 0) := by omega
  unfold quadraticCharacter
  rw [ite_eq_right hm0, ite_eq_right hm0, ite_eq_right (fun h => hneg h.1),
      ite_eq_right (fun h => hneg h.1)]
  congr 1
  apply Finsupp.prod_congr
  intro p hp
  rw [Int.natAbs_natCast] at hp
  obtain ⟨hpp, hpm, hp2⟩ := prime_dvd_ne_two_of_mem_support hm hp
  rw [kroneckerLocal_odd_eq_of_modEq hp2
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpm) h)]

private lemma quadraticGaussTau_mul_sq (k : ℤ) {u m : ℕ} (hm : Odd m)
    (hu : Nat.Coprime u m) :
    quadraticGaussTau (k * (u : ℤ) ^ 2) m = quadraticGaussTau k m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have : NeZero m := ⟨hm0⟩
  -- an inverse of `u²` modulo `m`
  let U : (ZMod m)ˣ := ZMod.unitOfCoprime (u ^ 2) (hu.pow_left 2)
  let w : ℕ := ((U⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hw : u ^ 2 * w ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hU : ((U : (ZMod m)ˣ) : ZMod m) = ((u ^ 2 : ℕ) : ZMod m) := rfl
    simp only [w, ZMod.natCast_val, ZMod.cast_id', id]
    rw [← Nat.cast_pow, ← hU]
    exact U.mul_inv
  unfold quadraticGaussTau
  refine Finset.sum_nbij' (fun b => (b * u ^ 2) % m) (fun b => (b * w) % m) ?_ ?_ ?_ ?_ ?_
  · intro b _
    simpa using Nat.mod_lt _ hm.pos
  · intro b _
    simpa using Nat.mod_lt _ hm.pos
  · intro b hb
    have hb' : b < m := by simpa using hb
    change (b * u ^ 2 % m * w) % m = b
    rw [Nat.mod_mul_mod, mul_assoc]
    have : b * (u ^ 2 * w) ≡ b * 1 [MOD m] := Nat.ModEq.mul_left b hw
    rw [this, mul_one, Nat.mod_eq_of_lt hb']
  · intro b hb
    have hb : b < m := by simpa using hb
    change (b * w % m * u ^ 2) % m = b
    rw [Nat.mod_mul_mod, mul_assoc]
    have : b * (w * u ^ 2) ≡ b * 1 [MOD m] := by
      rw [mul_comm w]; exact Nat.ModEq.mul_left b hw
    rw [this, mul_one, Nat.mod_eq_of_lt hb]
  · intro b _
    have hdm := Nat.div_add_mod (b * u ^ 2) m
    set r := (b * u ^ 2) % m with hr
    set q := (b * u ^ 2) / m with hq
    have hmod : ((r : ℕ) : ℤ) ≡ (b : ℤ) * (u : ℤ) ^ 2 [ZMOD m] := by
      have : ((b * u ^ 2 : ℕ) : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD m] := by
        rw [hr]; exact (Int.natCast_mod _ _ ▸ Int.mod_modEq _ _).symm
      push_cast at this
      exact this.symm
    rw [quadraticCharacter_congr_of_modEq hm hmod, quadraticCharacter_mul_sq_of_coprime hm hu]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k * q, ?_⟩
    have hc : ((b : ℂ) * (u : ℂ) ^ 2) = (m : ℂ) * (q : ℂ) + (r : ℂ) := by
      exact_mod_cast hdm.symm
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    have hr' : (r : ℂ) = (b : ℂ) * (u : ℂ) ^ 2 - (m : ℂ) * (q : ℂ) := by
      linear_combination -hc
    push_cast
    rw [hr']
    field_simp
    ring

private lemma quadraticGauss_mul_sq (k : ℤ) {u m : ℕ} (hm : Odd m)
    (hu : Nat.Coprime u m) :
    quadraticGauss (k * (u : ℤ) ^ 2) m = quadraticGauss k m := by
  unfold quadraticGauss
  rw [quadraticGaussTau_mul_sq k hm hu]

/-! ### The terms of the Gauss–Euler series -/

/-- The term of `Z_h(α,β,γ;k₁,a)` at `(n₁, n₂, k₂)`, zero unless `n₁, n₂, k₂ ≥ 1` and
`(n₁n₂, aP_g) = 1`. -/
private noncomputable def gaussFactorTerm (g h : HolomorphicNewform) (alpha beta gamma : ℂ)
    (k1 : ℤ) (a : ℕ) (x : ℕ × ℕ × ℕ) : ℂ :=
  if 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ Nat.Coprime (x.1 * x.2.1) (a * badProduct g) then
    ((normalizedHeckeCoeff h x.1 : ℝ) : ℂ) * ((normalizedHeckeCoeff h x.2.1 : ℝ) : ℂ) *
      quadraticGauss (k1 * (x.2.2 : ℤ) ^ 2) (x.1 * x.2.1) /
      (((x.1 : ℂ) ^ (1 + alpha)) * ((x.2.1 : ℂ) ^ (1 + beta)) * ((x.2.2 : ℂ) ^ (2 * gamma)))
  else 0

private lemma mem_badPrimes_of_dvd_badProduct (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ badProduct g) : p ∈ badPrimes g := by
  unfold badProduct at hdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp hdvd
  have hqp : q.Prime := by
    unfold badPrimes at hq
    exact Nat.prime_of_mem_primeFactors hq
  rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]

private lemma gaussFactorTerm_zero (g h : HolomorphicNewform) (alpha beta gamma : ℂ) (k1 : ℤ)
    (a : ℕ) (x : ℕ × ℕ × ℕ) (hx : x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0) :
    gaussFactorTerm g h alpha beta gamma k1 a x = 0 := by
  unfold gaussFactorTerm
  rw [ite_eq_right]
  rintro ⟨h1, h2, h3, -⟩
  omega

private lemma gaussFactorTerm_one (g h : HolomorphicNewform) (alpha beta gamma : ℂ) (k1 : ℤ)
    (a : ℕ) : gaussFactorTerm g h alpha beta gamma k1 a (1, 1, 1) = 1 := by
  unfold gaussFactorTerm
  rw [ite_eq_left ⟨one_pos, one_pos, one_pos, by simp⟩]
  simp only [ofReal_normalizedHeckeCoeff_one, mul_one, Nat.cast_one, one_pow, quadraticGauss_one,
    Complex.one_cpow, div_one]

private lemma gaussFactorTerm_mul (g h : HolomorphicNewform)
    (alpha beta gamma : ℂ) (k1 : ℤ) (a : ℕ) (x y : ℕ × ℕ × ℕ) (hx1 : 0 < x.1) (hx2 : 0 < x.2.1)
    (hx3 : 0 < x.2.2) (hy1 : 0 < y.1) (hy2 : 0 < y.2.1) (hy3 : 0 < y.2.2)
    (hcop : Nat.Coprime (x.1 * x.2.1 * x.2.2) (y.1 * y.2.1 * y.2.2)) :
    gaussFactorTerm g h alpha beta gamma k1 a (x.1 * y.1, x.2.1 * y.2.1, x.2.2 * y.2.2) =
      gaussFactorTerm g h alpha beta gamma k1 a x * gaussFactorTerm g h alpha beta gamma k1 a y :=
          by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only at hx1 hx2 hx3 hy1 hy2 hy3 hcop ⊢
  have dx1 : x1 ∣ x1 * x2 * x3 := dvd_mul_of_dvd_left (dvd_mul_right x1 x2) x3
  have dx2 : x2 ∣ x1 * x2 * x3 := dvd_mul_of_dvd_left (dvd_mul_left x2 x1) x3
  have dx3 : x3 ∣ x1 * x2 * x3 := dvd_mul_left x3 _
  have dx12 : x1 * x2 ∣ x1 * x2 * x3 := dvd_mul_right _ _
  have dy1 : y1 ∣ y1 * y2 * y3 := dvd_mul_of_dvd_left (dvd_mul_right y1 y2) y3
  have dy2 : y2 ∣ y1 * y2 * y3 := dvd_mul_of_dvd_left (dvd_mul_left y2 y1) y3
  have dy3 : y3 ∣ y1 * y2 * y3 := dvd_mul_left y3 _
  have dy12 : y1 * y2 ∣ y1 * y2 * y3 := dvd_mul_right _ _
  have c11 : Nat.Coprime x1 y1 := (hcop.coprime_dvd_left dx1).coprime_dvd_right dy1
  have c22 : Nat.Coprime x2 y2 := (hcop.coprime_dvd_left dx2).coprime_dvd_right dy2
  have cxy : Nat.Coprime (x1 * x2) (y1 * y2) := (hcop.coprime_dvd_left dx12).coprime_dvd_right dy12
  have c3x : Nat.Coprime y3 (x1 * x2) := ((hcop.coprime_dvd_left dx12).coprime_dvd_right dy3).symm
  have c3y : Nat.Coprime x3 (y1 * y2) := (hcop.coprime_dvd_left dx3).coprime_dvd_right dy12
  have hiff : Nat.Coprime (x1 * y1 * (x2 * y2)) (a * badProduct g) ↔
      Nat.Coprime (x1 * x2) (a * badProduct g) ∧ Nat.Coprime (y1 * y2) (a * badProduct g) := by
    rw [show x1 * y1 * (x2 * y2) = (x1 * x2) * (y1 * y2) by ring, Nat.coprime_mul_iff_left]
  have h2P : 2 ∣ a * badProduct g := dvd_mul_of_dvd_right (two_dvd_badProduct g) a
  unfold gaussFactorTerm
  simp only
  by_cases hCx : Nat.Coprime (x1 * x2) (a * badProduct g)
  · by_cases hCy : Nat.Coprime (y1 * y2) (a * badProduct g)
    · rw [ite_eq_left ⟨Nat.mul_pos hx1 hy1, Nat.mul_pos hx2 hy2, Nat.mul_pos hx3 hy3,
        hiff.mpr ⟨hCx, hCy⟩⟩, ite_eq_left ⟨hx1, hx2, hx3, hCx⟩, ite_eq_left ⟨hy1, hy2, hy3, hCy⟩]
      have hoddx : Odd (x1 * x2) := odd_of_coprime hCx h2P
      have hoddy : Odd (y1 * y2) := odd_of_coprime hCy h2P
      have hG : quadraticGauss (k1 * ((x3 * y3 : ℕ) : ℤ) ^ 2) (x1 * y1 * (x2 * y2)) =
          quadraticGauss (k1 * (x3 : ℤ) ^ 2) (x1 * x2) *
            quadraticGauss (k1 * (y3 : ℤ) ^ 2) (y1 * y2) := by
        rw [show x1 * y1 * (x2 * y2) = (x1 * x2) * (y1 * y2) by ring,
          quadraticGauss_mul_of_coprime _ _ _ hoddx hoddy cxy]
        congr 1
        · rw [show k1 * ((x3 * y3 : ℕ) : ℤ) ^ 2 = (k1 * (x3 : ℤ) ^ 2) * (y3 : ℤ) ^ 2 by
            push_cast; ring]
          exact quadraticGauss_mul_sq _ hoddx c3x
        · rw [show k1 * ((x3 * y3 : ℕ) : ℤ) ^ 2 = (k1 * (y3 : ℤ) ^ 2) * (x3 : ℤ) ^ 2 by
            push_cast; ring]
          exact quadraticGauss_mul_sq _ hoddy c3y
      rw [hG, ofReal_normalizedHeckeCoeff_mul_of_coprime h hx1 hy1 c11,
        ofReal_normalizedHeckeCoeff_mul_of_coprime h hx2 hy2 c22]
      simp only [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    · rw [ite_eq_right (fun hh => hCy (hiff.mp hh.2.2.2).2),
        ite_eq_right (show ¬(0 < y1 ∧ 0 < y2 ∧ 0 < y3 ∧ Nat.Coprime (y1 * y2) (a * badProduct g))
            from
          fun hh => hCy hh.2.2.2), mul_zero]
  · rw [ite_eq_right (fun hh => hCx (hiff.mp hh.2.2.2).1),
      ite_eq_right (show ¬(0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ Nat.Coprime (x1 * x2) (a * badProduct g)) from
        fun hh => hCx hh.2.2.2), zero_mul]

private lemma norm_natCast_cpow_one_add {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (1 + s)‖ = n * ‖(n : ℂ) ^ s‖ := by
  rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne'), Complex.cpow_one, norm_mul,
    Complex.norm_natCast]

private lemma norm_natCast_cpow_pos {n : ℕ} (hn : 0 < n) (s : ℂ) :
    0 < ‖(n : ℂ) ^ s‖ :=
  norm_pos_iff.mpr (by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd (Nat.cast_eq_zero.mp h) hn.ne')

private lemma summable_norm_gaussFactorTerm (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {alpha beta gamma : ℂ} (hα : 1 < alpha.re) (hβ : 1 < beta.re) (hγ : 1 / 2 < gamma.re)
    (k1 : ℤ) (a : ℕ) :
    Summable fun x => ‖gaussFactorTerm g h alpha beta gamma k1 a x‖ := by
  set A : ℕ → ℝ := fun n => ‖((normalizedHeckeCoeff h n : ℝ) : ℂ) * (n : ℂ) ^ (-alpha)‖
  set B : ℕ → ℝ := fun n => ‖((normalizedHeckeCoeff h n : ℝ) : ℂ) * (n : ℂ) ^ (-beta)‖
  set C : ℕ → ℝ := fun n => ‖(n : ℂ) ^ (-(2 * gamma))‖
  have hA : Summable A := (hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP h alpha hα).1
  have hB : Summable B := (hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP h beta hβ).1
  have hCs : Summable C := by
    have hre : (-(2 * gamma)).re = -(2 * gamma.re) := by simp
    have : C = fun n : ℕ => (n : ℝ) ^ (-(2 * gamma.re)) := by
      funext n
      simp only [C]
      rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (by rw [hre]; linarith), hre]
    rw [this]
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hprod : Summable fun x : ℕ × ℕ × ℕ => 2 * (A x.1 * (B x.2.1 * C x.2.2)) := by
    have hBC := hB.mul_of_nonneg hCs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have := hA.mul_of_nonneg hBC (fun _ => norm_nonneg _)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact this.mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hprod
  unfold gaussFactorTerm
  split_ifs with hc
  · obtain ⟨h1, h2, h3, -⟩ := hc
    have eA : A x.1 = ‖((normalizedHeckeCoeff h x.1 : ℝ) : ℂ)‖ / ‖(x.1 : ℂ) ^ alpha‖ := by
      simp only [A]
      rw [Complex.cpow_neg, norm_mul, norm_inv, div_eq_mul_inv]
    have eB : B x.2.1 = ‖((normalizedHeckeCoeff h x.2.1 : ℝ) : ℂ)‖ / ‖(x.2.1 : ℂ) ^ beta‖ := by
      simp only [B]
      rw [Complex.cpow_neg, norm_mul, norm_inv, div_eq_mul_inv]
    have eC : C x.2.2 = 1 / ‖(x.2.2 : ℂ) ^ (2 * gamma)‖ := by
      simp only [C]
      rw [Complex.cpow_neg, norm_inv, one_div]
    rw [eA, eB, eC, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_natCast_cpow_one_add h1, norm_natCast_cpow_one_add h2]
    have p1 := norm_natCast_cpow_pos h1 alpha
    have p2 := norm_natCast_cpow_pos h2 beta
    have p3 := norm_natCast_cpow_pos h3 (2 * gamma)
    have n1 : (0 : ℝ) < x.1 := by exact_mod_cast h1
    have n2 : (0 : ℝ) < x.2.1 := by exact_mod_cast h2
    have hG := norm_quadraticGauss_le_two_mul (k1 * (x.2.2 : ℤ) ^ 2) (x.1 * x.2.1)
    push_cast at hG
    set L1 := ‖((normalizedHeckeCoeff h x.1 : ℝ) : ℂ)‖
    set L2 := ‖((normalizedHeckeCoeff h x.2.1 : ℝ) : ℂ)‖
    have hL1 : 0 ≤ L1 := norm_nonneg _
    have hL2 : 0 ≤ L2 := norm_nonneg _
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * (L1 / ‖(x.1 : ℂ) ^ alpha‖ * (L2 / ‖(x.2.1 : ℂ) ^ beta‖ *
        (1 / ‖(x.2.2 : ℂ) ^ (2 * gamma)‖))) *
        ((x.1 : ℝ) * ‖(x.1 : ℂ) ^ alpha‖ * ((x.2.1 : ℝ) * ‖(x.2.1 : ℂ) ^ beta‖) *
          ‖(x.2.2 : ℂ) ^ (2 * gamma)‖) = L1 * L2 * (2 * ((x.1 : ℝ) * x.2.1)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hG (mul_nonneg hL1 hL2)
  · rw [norm_zero]
    positivity

/-! ### Local factors and the global series -/

private lemma gaussFactorTerm_prime_pow_of_not_mem (g h : HolomorphicNewform) (alpha beta gamma : ℂ)
    (k1 : ℤ) (a : ℕ) {p : ℕ} (hp : p.Prime) (hpS : p ∉ badPrimes g) (x : ℕ × ℕ × ℕ) :
    gaussFactorTerm g h alpha beta gamma k1 a (p ^ x.1, p ^ x.2.1, p ^ x.2.2) =
      if p ∣ a ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0) then 0
      else
        ((normalizedHeckeCoeff h (p ^ x.1) : ℝ) : ℂ) *
          ((normalizedHeckeCoeff h (p ^ x.2.1) : ℝ) : ℂ) *
          quadraticGauss (k1 * ((p ^ x.2.2 : ℕ) : ℤ) ^ 2) (p ^ x.1 * p ^ x.2.1) /
          ((((p ^ x.1 : ℕ) : ℂ) ^ (1 + alpha)) * (((p ^ x.2.1 : ℕ) : ℂ) ^ (1 + beta)) *
            (((p ^ x.2.2 : ℕ) : ℂ) ^ (2 * gamma))) := by
  unfold gaussFactorTerm
  simp only
  have hpos : ∀ n, 0 < p ^ n := fun n => pow_pos hp.pos n
  have hpP : ¬ p ∣ badProduct g := fun hd => hpS (mem_badPrimes_of_dvd_badProduct g hp hd)
  have hcopiff : Nat.Coprime (p ^ x.1 * p ^ x.2.1) (a * badProduct g) ↔
      ¬ (p ∣ a ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0)) := by
    rw [← pow_add]
    by_cases h0 : x.1 + x.2.1 = 0
    · have h1 : x.1 = 0 := by omega
      have h2 : x.2.1 = 0 := by omega
      rw [h0, pow_zero]
      simp [h1, h2]
    · rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero h0), Nat.Prime.coprime_iff_not_dvd hp,
        Nat.Prime.dvd_mul hp]
      have : x.1 ≠ 0 ∨ x.2.1 ≠ 0 := by omega
      simp [this, hpP]
  by_cases hc : p ∣ a ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0)
  · rw [ite_eq_left hc, ite_eq_right (fun hh => (hcopiff.mp hh.2.2.2) hc)]
  · rw [ite_eq_right hc, ite_eq_left ⟨hpos _, hpos _, hpos _, hcopiff.mpr hc⟩]

private lemma hasSum_gaussFactorTerm_prime_pow_of_mem (g h : HolomorphicNewform) (alpha beta gamma
    : ℂ)
    (hγ : 1 / 2 < gamma.re) (k1 : ℤ) (a : ℕ) {p : ℕ} (hp : p.Prime) (hpS : p ∈ badPrimes g) :
    HasSum (fun x : ℕ × ℕ × ℕ => gaussFactorTerm g h alpha beta gamma k1 a
      (p ^ x.1, p ^ x.2.1, p ^ x.2.2)) (1 - (p : ℂ) ^ (-(2 * gamma)))⁻¹ := by
  set r : ℂ := (p : ℂ) ^ (-(2 * gamma)) with hrdef
  have hr : ‖r‖ < 1 := by
    rw [hrdef, Complex.norm_natCast_cpow_of_pos hp.pos]
    have hre : (-(2 * gamma)).re = -(2 * gamma.re) := by simp
    rw [hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hpP : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hpS
  let e : ℕ → ℕ × ℕ × ℕ := fun c => (0, 0, c)
  have he : Function.Injective e := by
    intro c d hcd
    simpa [e] using hcd
  have hoff : ∀ x ∉ Set.range e,
      gaussFactorTerm g h alpha beta gamma k1 a (p ^ x.1, p ^ x.2.1, p ^ x.2.2) = 0 := by
    rintro ⟨i, j, c⟩ hx
    have hij : i ≠ 0 ∨ j ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hx ⟨c, by simp [e, hh.1, hh.2]⟩
    unfold gaussFactorTerm
    rw [ite_eq_right]
    rintro ⟨-, -, -, hcop⟩
    have h1 : p ∣ p ^ i * p ^ j := by
      rcases hij with h | h
      · exact (dvd_pow_self p h).mul_right _
      · exact (dvd_pow_self p h).mul_left _
    have h2 : p ∣ a * badProduct g := dvd_mul_of_dvd_right hpP a
    have := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  rw [← he.hasSum_iff hoff]
  have hfun : (fun x : ℕ × ℕ × ℕ => gaussFactorTerm g h alpha beta gamma k1 a
      (p ^ x.1, p ^ x.2.1, p ^ x.2.2)) ∘ e = fun c => r ^ c := by
    funext c
    simp only [Function.comp, e, pow_zero]
    unfold gaussFactorTerm
    rw [ite_eq_left ⟨one_pos, one_pos, pow_pos hp.pos c, by simp⟩]
    simp only [mul_one, ofReal_normalizedHeckeCoeff_one, quadraticGauss_one, Nat.cast_one,
      Complex.one_cpow, one_mul]
    rw [hrdef, Complex.cpow_neg, inv_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul, one_div]
  rw [hfun]
  exact hasSum_geometric_of_norm_lt_one hr

private lemma gaussEulerSeries_eq_tsum_gaussFactorTerm (g h : HolomorphicNewform) {alpha beta gamma
    : ℂ}
    (hα : 1 < alpha.re) (hβ : 1 < beta.re) (hγ : 1 / 2 < gamma.re) (k1 : ℤ) (a : ℕ)
    (hs : Summable (gaussFactorTerm g h alpha beta gamma k1 a)) :
    gaussEulerSeries g h alpha beta gamma k1 a =
      ∑' x, gaussFactorTerm g h alpha beta gamma k1 a x := by
  unfold gaussEulerSeries
  rw [ite_eq_left ⟨hα, hβ, hγ⟩]
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun y => (y.2.1, y.2.2, y.1)
      invFun := fun x => (x.2.2, (x.1, x.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : Summable (fun y => gaussFactorTerm g h alpha beta gamma k1 a (e y)) :=
    e.summable_iff.mpr hs
  rw [← e.tsum_eq, hu.tsum_prod' (fun b => hu.prod_factor b)]
  congr 1
  funext k2
  by_cases hk : 0 < k2
  · rw [ite_eq_left hk]
    congr 1
    funext n
    change _ = gaussFactorTerm g h alpha beta gamma k1 a (n.1, n.2, k2)
    unfold gaussFactorTerm
    by_cases hc : 0 < n.1 ∧ 0 < n.2 ∧ Nat.Coprime (n.1 * n.2) (a * badProduct g)
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hk, hc.2.2⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun hh => hc ⟨hh.1, hh.2.1, hh.2.2.2⟩)]
  · rw [ite_eq_right hk]
    symm
    have : ∀ c : ℕ × ℕ, gaussFactorTerm g h alpha beta gamma k1 a (e (k2, c)) = 0 :=
      fun c => gaussFactorTerm_zero g h alpha beta gamma k1 a _ (Or.inr (Or.inr (by
        change k2 = 0
        omega)))
    simp [this]

private lemma eq_inv_mul_of_eq_mul {Z R qa qb w l1 l2 l3 : ℂ} (hqa : qa ≠ 0) (hqb : qb ≠ 0)
    (hw : w ≠ 0) (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (h3 : l3 ≠ 0)
    (hR : R = Z * qa * qb * w⁻¹ * l1 * l2 * l3) :
    Z = qa⁻¹ * qb⁻¹ * R * w * l1⁻¹ * l2⁻¹ * l3⁻¹ := by
  rw [hR]
  field_simp

/-- Fixed-level Gauss–Euler factorization: for `h ∈ ℋ_g`, signed squarefree `k₁ ≠ 0`, `a ≥ 1`,
`Re α, Re β > 1` and `Re γ > 1/2`,
`Z_h(α,β,γ;k₁,a) = L^{(S_g)}(1/2+α, h ⊗ χ_{Δ(k₁)}) L^{(S_g)}(1/2+β, h ⊗ χ_{Δ(k₁)})
Y_h(α,β,γ;k₁,a)`. -/
theorem gaussEulerSeries_eq_mul_residual (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) {a : ℕ}
    (ha : 1 ≤ a) {alpha beta gamma : ℂ} (hα : 1 < alpha.re) (hβ : 1 < beta.re)
    (hγ : 1 / 2 < gamma.re) :
    gaussEulerSeries g h alpha beta gamma k1 a =
      deletedTwistL h (frequencyDiscriminant k1) (badPrimes g) (1 / 2 + alpha) *
        deletedTwistL h (frequencyDiscriminant k1) (badPrimes g) (1 / 2 + beta) *
        gaussEulerResidual g h alpha beta gamma k1 a := by
  classical
  have hs := summable_norm_gaussFactorTerm hRP g h hα hβ hγ k1 a
  rw [gaussEulerSeries_eq_tsum_gaussFactorTerm g h hα hβ hγ k1 a hs.of_norm]
  have hE := hasProd_tsum_triple_of_multiplicative (gaussFactorTerm g h alpha beta gamma k1 a)
    (gaussFactorTerm_one g h alpha beta gamma k1 a) (gaussFactorTerm_zero g h alpha beta gamma k1 a)
    (fun x y hx1 hx2 hx3 hy1 hy2 hy3 hcop =>
      gaussFactorTerm_mul g h alpha beta gamma k1 a x y hx1 hx2 hx3 hy1 hy2 hy3 hcop) hs
  set S := badPrimes g with hS
  set h' := primitiveTwist h (frequencyDiscriminant k1) with hh'
  let T : Finset Nat.Primes := S.subtype Nat.Prime
  have hmemT : ∀ p : Nat.Primes, p ∈ T ↔ (p : ℕ) ∈ S := fun p => Finset.mem_subtype
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hprodT : ∀ f : ℕ → ℂ, ∏ p ∈ T, f p = ∏ p ∈ S, f p := by
    intro f
    refine Finset.prod_bij (fun p _ => (p : ℕ)) (fun p hp => (hmemT p).mp hp)
      (fun p _ q _ hpq => Subtype.ext hpq)
      (fun b hb => ⟨⟨b, hSprime b hb⟩, (hmemT _).mpr hb, rfl⟩) (fun _ _ => rfl)
  have hnorm : ∀ (p : Nat.Primes) (s : ℂ), 1 < s.re → ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    intro p s hs1
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hre1 : 1 < ((1 / 2 : ℂ) + alpha).re := by simp; linarith
  have hre2 : 1 < ((1 / 2 : ℂ) + beta).re := by simp; linarith
  have hre3 : 1 < (1 + alpha + beta).re := by simp; linarith
  have hz1 : 1 < (1 + 2 * alpha).re := by simp; linarith
  have hz3 : 1 < (1 + 2 * beta).re := by simp; linarith
  let Qa : Nat.Primes → ℂ := fun p =>
    (reciprocalLocalPolynomial h' p).eval (((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + alpha)))
  let Qb : Nat.Primes → ℂ := fun p =>
    (reciprocalLocalPolynomial h' p).eval (((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + beta)))
  let W : Nat.Primes → ℂ := fun p => 1 - ((p : ℕ) : ℂ) ^ (-(1 + alpha + beta))
  let L1 : Nat.Primes → ℂ := fun p => symmetricSquareLocalFactor h p (1 + 2 * alpha)
  let L2 : Nat.Primes → ℂ := fun p => symmetricSquareLocalFactor h p (1 + alpha + beta)
  let L3 : Nat.Primes → ℂ := fun p => symmetricSquareLocalFactor h p (1 + 2 * beta)
  let R : Nat.Primes → ℂ := fun p => gaussRegularLocalFactor g h p alpha beta gamma k1 a
  have hQa : ∀ p, Qa p ≠ 0 := fun p =>
    reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h' p.2 (hnorm p _ hre1)
  have hQb : ∀ p, Qb p ≠ 0 := fun p =>
    reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h' p.2 (hnorm p _ hre2)
  have hW : ∀ p, W p ≠ 0 := by
    intro p hW0
    have h1 := hnorm p _ hre3
    have h2 : ((p : ℕ) : ℂ) ^ (-(1 + alpha + beta)) = 1 := by
      have : W p = 0 := hW0
      simp only [W] at this
      linear_combination -this
    rw [h2, norm_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨hL1ne, -⟩ := symmetricSquareLocalFactor_summable hRP h hz1
  obtain ⟨hL2ne, -⟩ := symmetricSquareLocalFactor_summable hRP h hre3
  obtain ⟨hL3ne, -⟩ := symmetricSquareLocalFactor_summable hRP h hz3
  -- the local identity
  have hloc : ∀ p : Nat.Primes,
      (∑' x : ℕ × ℕ × ℕ, gaussFactorTerm g h alpha beta gamma k1 a
        ((p : ℕ) ^ x.1, (p : ℕ) ^ x.2.1, (p : ℕ) ^ x.2.2)) =
      (if p ∈ T then 1 else (Qa p)⁻¹) * (if p ∈ T then 1 else (Qb p)⁻¹) * R p *
        (if p ∈ T then 1 else W p) * (if p ∈ T then 1 else (L1 p)⁻¹) *
        (if p ∈ T then 1 else (L2 p)⁻¹) * (if p ∈ T then 1 else (L3 p)⁻¹) := by
    intro p
    by_cases hpT : p ∈ T
    · simp only [hpT, ite_true, one_mul, mul_one]
      have hpS : (p : ℕ) ∈ S := (hmemT p).mp hpT
      rw [(hasSum_gaussFactorTerm_prime_pow_of_mem g h alpha beta gamma hγ k1 a p.2 hpS).tsum_eq]
      simp only [R]
      unfold gaussRegularLocalFactor
      rw [ite_eq_left hpS]
    · simp only [hpT, ite_false]
      have hpS : (p : ℕ) ∉ S := fun hh => hpT ((hmemT p).mpr hh)
      obtain ⟨Z, hZ, hRZ⟩ := hRP.exists_hasSum_gaussRegularLocalFactor_eq g h alpha beta gamma hα hβ
        hγ k1 hk1 a p p.2 hpS
      have hZ' : HasSum (fun x : ℕ × ℕ × ℕ => gaussFactorTerm g h alpha beta gamma k1 a
          ((p : ℕ) ^ x.1, (p : ℕ) ^ x.2.1, (p : ℕ) ^ x.2.2)) Z := by
        convert hZ using 1
        funext x
        exact gaussFactorTerm_prime_pow_of_not_mem g h alpha beta gamma k1 a p.2 hpS x
      rw [hZ'.tsum_eq]
      exact eq_inv_mul_of_eq_mul (hQa p) (hQb p) (hW p) (hL1ne p) (hL2ne p) (hL3ne p) hRZ
  -- the infinite products
  have HA : HasProd (fun p : Nat.Primes => if p ∈ T then 1 else (Qa p)⁻¹)
      (deletedTwistL h (frequencyDiscriminant k1) S (1 / 2 + alpha)) := by
    have h0 := (unitaryL_hasProd_euler hRP h' ((1 / 2 : ℂ) + alpha) hre1).1
    have h1 := hasProd_ite_mem_one h0 T (fun p _ => inv_ne_zero (hQa p))
    convert h1 using 1
    unfold deletedTwistL twistL
    simp only [inv_inv]
    congr 1
    rw [Finset.filter_true_of_mem hSprime, ← hprodT]
  have HB : HasProd (fun p : Nat.Primes => if p ∈ T then 1 else (Qb p)⁻¹)
      (deletedTwistL h (frequencyDiscriminant k1) S (1 / 2 + beta)) := by
    have h0 := (unitaryL_hasProd_euler hRP h' ((1 / 2 : ℂ) + beta) hre2).1
    have h1 := hasProd_ite_mem_one h0 T (fun p _ => inv_ne_zero (hQb p))
    convert h1 using 1
    unfold deletedTwistL twistL
    simp only [inv_inv]
    congr 1
    rw [Finset.filter_true_of_mem hSprime, ← hprodT]
  have HR : HasProd R (gaussRegularNumerator g h alpha beta gamma k1 a) := by
    set η : ℝ := min (1 / 4) ((gamma.re - 1 / 2) / 2) with hηdef
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η < 1 / 3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη2 : η ≤ (gamma.re - 1 / 2) / 2 := min_le_right _ _
    have hmem : (alpha, beta, gamma) ∈ liNumeratorRegion η := by
      refine ⟨?_, ?_, ?_⟩
      · change -η / 2 ≤ alpha.re
        linarith
      · change -η / 2 ≤ beta.re
        linarith
      · change 1 / 2 + η ≤ gamma.re
        linarith
    have hsum :=
      hRP.summable_norm_gaussRegularLocalFactor_sub_one g h hh η hη0 hη1 k1 hsq hk1 a ha _ hmem
    exact hasProd_tprod_of_summable_norm_sub_one R hsum
  have HW : HasProd (fun p : Nat.Primes => if p ∈ T then 1 else W p)
      (analyticZetaInverse (1 + alpha + beta) /
        ∏ p ∈ S, (1 - (p : ℂ) ^ (-(1 + alpha + beta)))) := by
    have h0 := riemannZeta_eulerProduct_hasProd hre3
    have hζ : riemannZeta (1 + alpha + beta) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre3
    have h1 := h0.inv₀ hζ
    simp only [inv_inv] at h1
    have h2 := hasProd_ite_mem_one h1 T (fun p _ => hW p)
    convert h2 using 1
    have hne1 : (1 + alpha + beta) ≠ 1 := by
      intro hh
      rw [hh] at hre3
      simp at hre3
    unfold analyticZetaInverse
    rw [ite_eq_right hne1, div_eq_mul_inv, one_div, ← Finset.prod_inv_distrib]
    congr 1
    rw [← hprodT]
  have hsymL : ∀ z : ℂ, 1 < z.re →
      HasProd (fun p : Nat.Primes => symmetricSquareLocalFactor h p z) (symmetricSquareL h z) ∧
        symmetricSquareL h z ≠ 0 := by
    intro z hz
    exact ⟨symmetricSquareL_hasProd_euler hRP h hz, symmetricSquareL_ne_zero_of_one_lt_re hRP h hz⟩
  have HL : ∀ z : ℂ, 1 < z.re →
      HasProd (fun p : Nat.Primes => if p ∈ T then 1 else (symmetricSquareLocalFactor h p z)⁻¹)
        (deletedSymmetricSquareL h S z)⁻¹ := by
    intro z hz
    obtain ⟨hp0, hne⟩ := hsymL z hz
    obtain ⟨hLne, -⟩ := symmetricSquareLocalFactor_summable hRP h hz
    have h1 := hp0.inv₀ hne
    have h2 := hasProd_ite_mem_one h1 T (fun p _ => inv_ne_zero (hLne p))
    convert h2 using 1
    unfold deletedSymmetricSquareL
    simp only [inv_inv]
    rw [mul_inv, Finset.prod_inv_distrib, inv_inv, ← hprodT]
  have Hall := (((((HA.mul HB).mul HR).mul HW).mul (HL _ hz1)).mul (HL _ hre3)).mul (HL _ hz3)
  rw [show (fun p : Nat.Primes => ∑' x : ℕ × ℕ × ℕ, gaussFactorTerm g h alpha beta gamma k1 a
      ((p : ℕ) ^ x.1, (p : ℕ) ^ x.2.1, (p : ℕ) ^ x.2.2)) = _ from funext hloc] at hE
  rw [hE.unique Hall]
  unfold gaussEulerResidual
  ring

/-! ### The four-copy cutoff partition -/

/-- If `liCutoff x ≠ 0` then `x ∈ Icc 3/4 2`. -/
private theorem mem_Icc_of_liCutoff_ne_zero {x : ℝ} (hx : liCutoff x ≠ 0) : x ∈ Set.Icc (3 / 4 : ℝ)
    2 := by
  constructor
  · by_contra h
    exact hx (liCutoff_eq_zero_of_le (le_of_not_ge h))
  · by_contra h
    exact hx (liCutoff_eq_zero_of_ge (le_of_not_ge h))

/-- When both coupled cutoffs are nonzero, the ratio `n R / N` lies in `Icc 3/8 (8/3)`. -/
private theorem mem_Icc_of_liCutoff_mul_ne_zero {r R n N : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hN : 0 < N) (h : liCutoff (r / R) * liCutoff (r * n / N) ≠ 0) :
    n * R / N ∈ Set.Icc (3 / 8 : ℝ) (8 / 3) := by
  have ha := mem_Icc_of_liCutoff_ne_zero (mul_ne_zero_iff.mp h).1
  have hb := mem_Icc_of_liCutoff_ne_zero (mul_ne_zero_iff.mp h).2
  have ha0 : 0 < r / R := div_pos hr hR
  have he : (r * n / N) / (r / R) = n * R / N := by field_simp
  rw [← he]
  constructor
  · apply (le_div_iff₀ ha0).mpr
    nlinarith [ha.2, hb.1]
  · apply (div_le_iff₀ ha0).mpr
    nlinarith [ha.1, hb.2]

/-- The four-copy cutoff `V_*(x) = 1` on `Icc 1/4 3` for the product-form `liCutoff`. -/
private theorem liSeparationCutoff_eq_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 3) :
    liSeparationCutoff x = 1 := by
  simp only [liSeparationCutoff, liCutoff]
  simp only [show 4 * (x / 2) - 3 = 2 * x - 3 by ring, show 2 * (x / 2) - 3 = x - 3 by ring,
    show 4 * (2 * x) - 3 = 8 * x - 3 by ring, show 2 * (2 * x) - 3 = 4 * x - 3 by ring,
    show 4 * (4 * x) - 3 = 16 * x - 3 by ring, show 2 * (4 * x) - 3 = 8 * x - 3 by ring]
  have ha1 : Real.smoothTransition (x - 3) = 0 :=
    Real.smoothTransition.zero_of_nonpos (x := x - 3) (by linarith [hx.2])
  have ha5 : Real.smoothTransition (16 * x - 3) = 1 :=
    Real.smoothTransition.one_of_one_le (x := 16 * x - 3) (by nlinarith [hx.1])
  have hA : Real.smoothTransition (2 * x - 3) * (1 - Real.smoothTransition (4 * x - 3)) = 0 := by
    by_cases h : 2 * x - 3 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * x - 3) h]
      ring
    · have hgt : 1 ≤ 4 * x - 3 := by nlinarith
      rw [Real.smoothTransition.one_of_one_le (x := 4 * x - 3) hgt]
      ring
  have hB : Real.smoothTransition (4 * x - 3) * (1 - Real.smoothTransition (8 * x - 3)) = 0 := by
    by_cases h : 4 * x - 3 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * x - 3) h]
      ring
    · have hgt : 1 ≤ 8 * x - 3 := by nlinarith
      rw [Real.smoothTransition.one_of_one_le (x := 8 * x - 3) hgt]
      ring
  rw [ha1, ha5]
  nlinarith [hA, hB]

/-- If `G(r/R) G(rn/N) ≠ 0` for positive `r, R, N`, then `V_*(nR/N) = 1`, where
`G = liCutoff` and `V_* = liSeparationCutoff`. (`n` is taken real.) -/
theorem liSeparationCutoff_eq_one {r R n N : ℝ} (hr : 0 < r) (hR : 0 < R) (hN : 0 < N)
    (h : liCutoff (r / R) * liCutoff (r * n / N) ≠ 0) : liSeparationCutoff (n * R / N) = 1 := by
  have hx := mem_Icc_of_liCutoff_mul_ne_zero hr hR hN h
  exact liSeparationCutoff_eq_one_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩

end AnalyticRankExpDecay

end
