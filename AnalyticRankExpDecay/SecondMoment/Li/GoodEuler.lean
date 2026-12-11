module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.NumberTheory.Quadratic.GaussSums
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.EulerProduct
import AnalyticRankExpDecay.Twists.GaussTable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Li's local Euler factor at a good prime

Li's rational Euler calculation (Li, Lemma 2.5): at a prime `p ∉ S_g` the local
factor `gaussRegularLocalFactor g h p α β γ k₁ a` of the Gauss-sum series `Z_h(α, β, γ; k₁, a)`
is the local triple series

`∑_{i,j,c} λ_h(p^i) λ_h(p^j) G_{k₁ p^{2c}}(p^{i+j}) p^{-i(1+α) - j(1+β) - 2γc}`

(with `i = j = 0` when `p ∣ a`) times the reciprocal standard factors of `h ⊗ χ_{Δ(k₁)}`, the
reciprocal local zeta factor and the three symmetric-square local factors.

The proof uses the Gauss sum prime-power table (`quadraticGauss_prime_pow_eq`), the Hecke
recurrence at prime powers (`normalizedHeckeCoeff_prime_pow`), which gives
`∑_i λ_h(p^i) X^i = 1 / Q_{h,p}(X)`, and Deligne's bound `|λ_h(p^i)| ≤ i + 1`
(`hRP.norm_satake_le_one`) for absolute convergence. The sum over `c` is computed first for each
`b = i + j` (a geometric tail plus at most one extra term); the sum over `(i, j)` is then grouped
along antidiagonals into the coefficients of `1 / (Q_{h,p}(x t) Q_{h,p}(y t))` at `t = p^{1-γ}`
and split into parity parts.

## Main results

* `RamanujanPetersson.exists_hasSum_gaussRegularLocalFactor_eq`: Li's Lemma 2.5.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.5, pp. 706–707.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open AnalyticRankExpDecay.SquarePair

/-! ### Complex powers of prime powers -/

private lemma inv_natCast_pow_cpow (p i : ℕ) (s : ℂ) :
    ((((p ^ i : ℕ) : ℂ)) ^ s)⁻¹ = ((p : ℂ) ^ (-s)) ^ i := by
  rw [natCast_pow_cpow, Complex.cpow_neg, inv_pow]

private lemma norm_prime_cpow_eq (p : ℕ) (hp : p.Prime) (s : ℂ) :
    ‖(p : ℂ) ^ s‖ = (p : ℝ) ^ s.re :=
  Complex.norm_natCast_cpow_of_pos hp.pos s

/-! ### Hecke coefficients at prime powers -/

/-- `‖λ_h(p^i)‖ ≤ i + 1` in `ℂ`, by Deligne's bound. -/
lemma norm_normalizedHeckeCoeff_prime_pow_le (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (a : ℕ) :
    ‖((normalizedHeckeCoeff h (p ^ a) : ℝ) : ℂ)‖ ≤ (a : ℝ) + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_normalizedHeckeCoeff_prime_pow_le hRP h p hp a

/-- The Hecke generating series at a prime: `∑_i λ_h(p^i) z^i = 1 / Q_{h,p}(z)` for `|z| < 1`. -/
private lemma hasSum_heckeCoeff_prime_pow (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun i => ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ) * z ^ i)
      ((reciprocalLocalPolynomial h p).eval z)⁻¹ := by
  obtain ⟨-, H⟩ := hasSum_recurrence (fun i => ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ))
    ((normalizedHeckeCoeff h p : ℝ) : ℂ) (if p ∣ level h then (0 : ℂ) else 1)
    (by simp [ofReal_normalizedHeckeCoeff_one]) (by simp) (fun i =>
        normalizedHeckeCoeff_prime_pow_rec h hp i)
    (fun i => norm_normalizedHeckeCoeff_prime_pow_le hRP h hp i) hz
  rw [reciprocalLocalPolynomial_eval_eq_quadratic]
  exact H

/-- The antidiagonal coefficient `∑_{i+j=n} λ_h(p^i) x^i λ_h(p^j) y^j`. -/
private noncomputable def pairCoeff (h : HolomorphicNewform) (p : ℕ) (x y : ℂ) (n : ℕ) : ℂ :=
  ∑ ij ∈ Finset.antidiagonal n,
    (((normalizedHeckeCoeff h (p ^ ij.1) : ℝ) : ℂ) * x ^ ij.1) *
      (((normalizedHeckeCoeff h (p ^ ij.2) : ℝ) : ℂ) * y ^ ij.2)

private lemma pairCoeff_eq_localPairCoeff (h : HolomorphicNewform) (p : ℕ) (x y : ℂ) (n : ℕ) :
    pairCoeff h p x y n = localPairCoeff h p x y n := by
  unfold pairCoeff localPairCoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `∑_n pairCoeff(n) t^n = 1 / (Q_{h,p}(x t) Q_{h,p}(y t))`. -/
private lemma hasSum_pairCoeff (hRP : RamanujanPetersson) (h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime)
    {x y t : ℂ} (hx : ‖x * t‖ < 1) (hy : ‖y * t‖ < 1) :
    HasSum (fun n => pairCoeff h p x y n * t ^ n) (localPairGenerating h p x y t) := by
  set α : ℕ → ℂ := fun i => ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ)
  have hαb : ∀ i, ‖α i‖ ≤ i + 1 := fun i => norm_normalizedHeckeCoeff_prime_pow_le hRP h hp i
  have hsA := summable_norm_coeff_pow α hαb hx
  have hsB := summable_norm_coeff_pow α hαb hy
  have hA := hasSum_heckeCoeff_prime_pow hRP h hp hx
  have hB := hasSum_heckeCoeff_prime_pow hRP h hp hy
  have key := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsA hsB
  rw [hA.tsum_eq, hB.tsum_eq] at key
  have hS := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsA hsB).of_norm.hasSum
  rw [← key] at hS
  unfold localPairGenerating
  rw [mul_inv]
  refine hS.congr_fun fun n => ?_
  unfold pairCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← hij, mul_pow, mul_pow, pow_add]
  ring

/-! ### Generic summation lemmas -/

/-- The parity part of a power series. -/
private lemma hasSum_parity (c : ℕ → ℂ) (t A B : ℂ) (m : ℕ)
    (hA : HasSum (fun n => c n * t ^ n) A) (hB : HasSum (fun n => c n * (-t) ^ n) B) :
    HasSum (fun n => if Even (n + m) then c n * t ^ n else 0) ((A + (-1) ^ m * B) / 2) := by
  have := (hA.add (hB.mul_left ((-1) ^ m))).div_const 2
  refine this.congr_fun fun n => ?_
  rw [neg_pow t n]
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd m with hm | hm
  · rw [ite_eq_left (hn.add hm), hn.neg_one_pow, hm.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hn.add_odd hm)), hn.neg_one_pow,
      hm.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hn.add_even hm)), hn.neg_one_pow,
      hm.neg_one_pow]; ring
  · rw [ite_eq_left (hn.add_odd hm), hn.neg_one_pow, hm.neg_one_pow]; ring

/-- A finitely supported indicator series. -/
private lemma hasSum_finset_ite (s : Finset ℕ) (f : ℕ → ℂ) :
    HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, f n) := by
  have := hasSum_sum_of_ne_finset_zero (s := s) (f := fun n => if n ∈ s then f n else 0)
    (L := SummationFilter.unconditional ℕ)
    (fun n hn => by simp [hn])
  convert this using 1
  exact (Finset.sum_congr rfl fun n hn => by simp [hn]).symm

/-- The geometric tail `∑_{c ≥ e} w^c X = X w^e / (1 - w)`. -/
private lemma hasSum_geometric_tail {w : ℂ} (hw : ‖w‖ < 1) (e : ℕ) (X : ℂ) :
    HasSum (fun c => w ^ c * (if e ≤ c then X else 0)) (X * w ^ e / (1 - w)) := by
  have hz : ∑ i ∈ Finset.range e, w ^ i * (if e ≤ i then X else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      simp [Nat.not_le.mpr hi]
  refine (hasSum_nat_add_iff' (f := fun c => w ^ c * (if e ≤ c then X else 0)) e).mp ?_
  rw [hz, sub_zero]
  have := (hasSum_geometric_of_norm_lt_one hw).mul_left (X * w ^ e)
  convert this using 1
  · funext n
    simp only [Nat.le_add_left, ite_true]
    ring
  · rw [div_eq_mul_inv]

/-! ### The Gauss sums at prime powers -/

/-- The Gauss sum `G_{k₁ p^{2c}}(p^b)` for `b ≥ 1`, from the prime-power table: here
`p^{m₀ + 2c} ∥ k₁ p^{2c}` with `m₀ = v_p(k₁)`. -/
private lemma quadraticGauss_prime_pow {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {k1 : ℤ}
    (hk1 : k1 ≠ 0) (c b : ℕ) (hb : 1 ≤ b) :
    quadraticGauss (k1 * ((p ^ c : ℕ) : ℤ) ^ 2) (p ^ b) =
      if b ≤ padicValInt p k1 + 2 * c then
        (if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0)
      else if b = padicValInt p k1 + 2 * c + 1 then
        (if Even b then -((p : ℂ) ^ (padicValInt p k1 + 2 * c))
          else kroneckerLocal (k1 / (p : ℤ) ^ padicValInt p k1) p *
            (p : ℂ) ^ (padicValInt p k1 + 2 * c) * ((Real.sqrt p : ℝ) : ℂ))
      else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : (((p ^ c : ℕ) : ℤ)) ^ 2 = (p : ℤ) ^ (2 * c) := by push_cast; ring
  have hdiv : (p : ℤ) ^ padicValInt p k1 ∣ k1 :=
    (padicValInt_dvd_iff (padicValInt p k1) k1).mpr (Or.inr le_rfl)
  have hndiv : ¬ (p : ℤ) ^ (padicValInt p k1 + 1) ∣ k1 := by
    intro h
    rcases (padicValInt_dvd_iff (padicValInt p k1 + 1) k1).mp h with h | h
    · exact hk1 h
    · omega
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP0 : (p : ℤ) ^ (2 * c) ≠ 0 := pow_ne_zero _ hpz
  have hk0 : k1 * (p : ℤ) ^ (2 * c) ≠ 0 := mul_ne_zero hk1 hP0
  have hd1 : (p : ℤ) ^ (padicValInt p k1 + 2 * c) ∣ k1 * (p : ℤ) ^ (2 * c) := by
    rw [pow_add]; exact mul_dvd_mul hdiv dvd_rfl
  have hd2 : ¬ (p : ℤ) ^ (padicValInt p k1 + 2 * c + 1) ∣ k1 * (p : ℤ) ^ (2 * c) := by
    intro h
    rw [show padicValInt p k1 + 2 * c + 1 = (padicValInt p k1 + 1) + 2 * c by ring,
      pow_add] at h
    exact hndiv ((mul_dvd_mul_iff_right hP0).mp h)
  have hq : (k1 * (p : ℤ) ^ (2 * c)) / (p : ℤ) ^ (padicValInt p k1 + 2 * c) =
      k1 / (p : ℤ) ^ padicValInt p k1 := by
    generalize padicValInt p k1 = m at hdiv ⊢
    obtain ⟨r, rfl⟩ := hdiv
    have hpm : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ hpz
    have hpm2 : (p : ℤ) ^ (m + 2 * c) ≠ 0 := pow_ne_zero _ hpz
    rw [show (p : ℤ) ^ m * r * (p : ℤ) ^ (2 * c) = (p : ℤ) ^ (m + 2 * c) * r by ring,
      Int.mul_ediv_cancel_left _ hpm2, Int.mul_ediv_cancel_left _ hpm]
  rw [hP, (quadraticGauss_prime_pow_eq p hp hp2 (k1 * (p : ℤ) ^ (2 * c)) b hb
    (padicValInt p k1 + 2 * c) hd1 hd2), hq, quadraticCharacter_prime hp]

/-- The bound `|G_{k₁ p^{2c}}(p^b)| ≤ p^b`. -/
private lemma norm_quadraticGauss_prime_pow_le {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {k1 : ℤ}
    (hk1 : k1 ≠ 0) (c b : ℕ) :
    ‖quadraticGauss (k1 * ((p ^ c : ℕ) : ℤ) ^ 2) (p ^ b)‖ ≤ (p : ℝ) ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [quadraticGauss_one]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [quadraticGauss_prime_pow hp hp2 hk1 c b hb]
  split_ifs with h1 h2 h3 h4
  · rw [Complex.norm_natCast]; exact_mod_cast Nat.totient_le _
  · simp
  · rw [h3, norm_neg, norm_pow, Complex.norm_natCast]
    exact pow_le_pow_right₀ hp1 (by omega)
  · rw [h3, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), pow_succ]
    have hs : Real.sqrt p ≤ p := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc ‖kroneckerLocal (k1 / (p : ℤ) ^ padicValInt p k1) p‖ *
          (p : ℝ) ^ (padicValInt p k1 + 2 * c) * Real.sqrt p ≤
          1 * (p : ℝ) ^ (padicValInt p k1 + 2 * c) * p := by
          gcongr
          exact norm_kroneckerLocal_le_one _ _
      _ = _ := by ring
  · simp

/-! ### The sum over `c` at fixed `b = i + j` -/

private lemma totient_prime_pow_cast {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b) :
    ((Nat.totient (p ^ b) : ℕ) : ℂ) = (p : ℂ) ^ b * (1 - 1 / (p : ℂ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
    Nat.cast_one]
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

private lemma sqrt_prime_eq_cpow {p : ℕ} (hp : p.Prime) :
    ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) * (p : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p)]
  push_cast
  conv_lhs => rw [show (1 / 2 : ℂ) = 1 + (-(1 / 2 : ℂ)) by ring]
  rw [Complex.cpow_add _ _ hp0, Complex.cpow_one]

/-- `C₁ = u^{(m₀ mod 2) - m₀} (1 - 1/p) / (1 - u²)`. -/
private noncomputable def gaussEvenCoeff (p m0 : ℕ) (u : ℂ) : ℂ :=
  u ^ (((m0 % 2 : ℕ) : ℤ) - (m0 : ℤ)) * (1 - 1 / (p : ℂ)) / (1 - u ^ 2)

/-- `κ = -1/p` if `m₀ + 1` is even, `ε p^{-1/2}` otherwise. -/
private noncomputable def gaussOddWeight (p m0 : ℕ) (eps : ℂ) : ℂ :=
  if Even (m0 + 1) then -1 / (p : ℂ) else eps * (p : ℂ) ^ (-(1 / 2 : ℂ))

/-- `C₂ = κ u^{-m₀-1}`. -/
private noncomputable def gaussOddCoeff (p m0 : ℕ) (eps u : ℂ) : ℂ := gaussOddWeight p m0 eps *
    u ^ (-(m0 : ℤ) - 1)

/-- The closed form of `∑_c u^{2c} G_{k₁ p^{2c}}(p^b)`. -/
private noncomputable def gaussTailSum (p m0 : ℕ) (eps u : ℂ) (b : ℕ) : ℂ :=
  if b ≤ m0 then (if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0) / (1 - u ^ 2)
  else ((p : ℂ) * u) ^ b *
    (gaussEvenCoeff p m0 u * (if Even b then 1 else 0) +
      gaussOddCoeff p m0 eps u * (if Even (b + (m0 + 1)) then 1 else 0))

private lemma hasSum_gaussTailSum {p : ℕ} (hp : p.Prime) (m0 : ℕ) (eps u : ℂ) (hu : u ≠ 0)
    (hw : ‖u ^ 2‖ < 1) (G : ℕ → ℕ → ℂ) (hG0 : ∀ c, G c 0 = 1)
    (hG : ∀ c b, 1 ≤ b → G c b =
      if b ≤ m0 + 2 * c then (if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0)
      else if b = m0 + 2 * c + 1 then
        (if Even b then -((p : ℂ) ^ (m0 + 2 * c))
          else eps * (p : ℂ) ^ (m0 + 2 * c) * ((Real.sqrt p : ℝ) : ℂ))
      else 0)
    (b : ℕ) : HasSum (fun c => (u ^ 2) ^ c * G c b) (gaussTailSum p m0 eps u b) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw1 : 1 - u ^ 2 ≠ 0 := by
    intro h
    have : u ^ 2 = 1 := by linear_combination -h
    rw [this, norm_one] at hw
    exact lt_irrefl _ hw
  by_cases hbm : b ≤ m0
  · have hGc : ∀ c, G c b = if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0 := by
      intro c
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [hG0]
      · rw [hG c b hb, ite_eq_left (by omega)]
    have := (hasSum_geometric_of_norm_lt_one hw).mul_right
      (if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0)
    rw [gaussTailSum, ite_eq_left hbm]
    convert this using 1
    · funext c; rw [hGc, mul_comm]
    · rw [div_eq_inv_mul]
  · have hb : 1 ≤ b := by omega
    obtain ⟨d, rfl⟩ : ∃ d, b = m0 + d := ⟨b - m0, by omega⟩
    rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
    · have hGc : ∀ c, G c (m0 + 2 * e) =
          if e ≤ c then (if Even (m0 + 2 * e) then
            ((Nat.totient (p ^ (m0 + 2 * e)) : ℕ) : ℂ) else 0) else 0 := by
        intro c
        rw [hG c _ hb]
        by_cases hec : e ≤ c
        · rw [ite_eq_left (by omega), ite_eq_left hec]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hec]
      have := hasSum_geometric_tail hw e (if Even (m0 + 2 * e) then
            ((Nat.totient (p ^ (m0 + 2 * e)) : ℕ) : ℂ) else 0)
      convert this using 1
      · funext c; rw [hGc]
      · rw [gaussTailSum, ite_eq_right hbm]
        have hodd : ¬ Even (m0 + 2 * e + (m0 + 1)) := by
          rw [Nat.not_even_iff_odd]; exact ⟨m0 + e, by ring⟩
        rw [ite_eq_right hodd]
        by_cases hev : Even (m0 + 2 * e)
        · have hm0 : m0 % 2 = 0 := by
            have := Nat.even_iff.mp hev; omega
          rw [ite_eq_left hev, ite_eq_left hev, totient_prime_pow_cast hp hb, gaussEvenCoeff, hm0]
          simp only [Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
          field_simp
          ring
        · rw [ite_eq_right hev, ite_eq_right hev]; ring
    · have hGc : ∀ c, (u ^ 2) ^ c * G c (m0 + (2 * e + 1)) =
          (u ^ 2) ^ c * (if e + 1 ≤ c then (if Even (m0 + (2 * e + 1)) then
            ((Nat.totient (p ^ (m0 + (2 * e + 1))) : ℕ) : ℂ) else 0) else 0) +
          (if c = e then (u ^ 2) ^ e * (if Even (m0 + (2 * e + 1)) then -((p : ℂ) ^ (m0 + 2 * e))
            else eps * (p : ℂ) ^ (m0 + 2 * e) * ((Real.sqrt p : ℝ) : ℂ)) else 0) := by
        intro c
        rw [hG c _ hb]
        split_ifs <;> first | (exfalso; omega) | ring1 | (subst_vars; ring1)
      have := (hasSum_geometric_tail hw (e + 1) (if Even (m0 + (2 * e + 1)) then
            ((Nat.totient (p ^ (m0 + (2 * e + 1))) : ℕ) : ℂ) else 0)).add
        (hasSum_ite_eq e ((u ^ 2) ^ e * (if Even (m0 + (2 * e + 1)) then -((p : ℂ) ^ (m0 + 2 * e))
            else eps * (p : ℂ) ^ (m0 + 2 * e) * ((Real.sqrt p : ℝ) : ℂ))))
      convert this using 1
      · funext c; rw [hGc]
      · rw [gaussTailSum, ite_eq_right hbm]
        have hev' : Even (m0 + (2 * e + 1) + (m0 + 1)) := ⟨m0 + e + 1, by ring⟩
        rw [ite_eq_left hev', gaussOddCoeff, gaussOddWeight]
        by_cases hev : Even (m0 + (2 * e + 1))
        · have hm0 : m0 % 2 = 1 := by
            have := Nat.even_iff.mp hev; omega
          have hm1 : Even (m0 + 1) := by rw [Nat.even_iff]; omega
          rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev, ite_eq_left hm1,
            totient_prime_pow_cast hp hb, gaussEvenCoeff, hm0]
          simp only [Nat.cast_one, zpow_sub₀ hu, zpow_neg, zpow_natCast, zpow_one]
          field_simp
          ring
        · have hm1 : ¬ Even (m0 + 1) := by
            rw [Nat.even_iff]; have := Nat.even_iff.not.mp hev; omega
          rw [ite_eq_right hev, ite_eq_right hev, ite_eq_right hev, ite_eq_right hm1,
            sqrt_prime_eq_cpow hp]
          simp only [zpow_sub₀ hu, zpow_neg, zpow_natCast, zpow_one]
          field_simp
          ring

/-! ### Norm estimates -/

private lemma norm_prime_cpow_mul_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-(1 + s))‖ * p < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [norm_prime_cpow_eq p hp, ← Real.rpow_add_one (by positivity)]
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
  linarith

private lemma nonneg_of_forall {ι : Type*} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ f := fun i => h i

private lemma summable_succ_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun i : ℕ => ((i : ℝ) + 1) * r ^ i) := by
  have h1 : Summable (fun i : ℕ => ((i : ℝ) ^ 1 * r ^ i)) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have h2 : Summable (fun i : ℕ => r ^ i) := summable_geometric_of_lt_one hr0 hr1
  exact (h1.add h2).congr fun i => by ring

/-! ### The local identity -/

/-- **Li, Lemma 2.5** (Li's rational Euler calculation, pp. 706–707): for `h ∈ ℋ_g`, signed
squarefree `k₁ ≠ 0`, `a ≥ 1`, `Re α, Re β > 1`, `Re γ > 1/2` and every prime `p ∉ S_g`, the local
Euler factor `Z_{h,p}` of `Z_h(α,β,γ;k₁,a)` (the sum over `n₁ = p^i`, `n₂ = p^j`, `k₂ = p^c`, with
`i = j = 0` when `p ∣ a`) satisfies
`Z_{h,p} = L_p(1/2+α, h ⊗ χ_{Δ(k₁)}) L_p(1/2+β, h ⊗ χ_{Δ(k₁)}) Z_{2,h,p} /
(ζ_p(1+α+β) ∏_{z ∈ {1+2α, 1+α+β, 1+2β}} L_p(z, sym² h))`, written with the reciprocal standard
factors `Q_{h⊗χ_{Δ(k₁)},p}` multiplied out. -/
theorem RamanujanPetersson.exists_hasSum_gaussRegularLocalFactor_eq (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) (alpha beta gamma : ℂ) (hα : 1 < alpha.re) (hβ : 1 < beta.re)
    (hγ : 1 / 2 < gamma.re) (k1 : ℤ) (hk1 : k1 ≠ 0) (a : ℕ) (p : ℕ) (hp : p.Prime)
    (hpS : p ∉ badPrimes g) :
    ∃ Z : ℂ,
      HasSum (fun x : ℕ × ℕ × ℕ =>
        if p ∣ a ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0) then 0
        else
          ((normalizedHeckeCoeff h (p ^ x.1) : ℝ) : ℂ) *
            ((normalizedHeckeCoeff h (p ^ x.2.1) : ℝ) : ℂ) *
            quadraticGauss (k1 * ((p ^ x.2.2 : ℕ) : ℤ) ^ 2) (p ^ x.1 * p ^ x.2.1) /
            ((((p ^ x.1 : ℕ) : ℂ) ^ (1 + alpha)) * (((p ^ x.2.1 : ℕ) : ℂ) ^ (1 + beta)) *
              (((p ^ x.2.2 : ℕ) : ℂ) ^ (2 * gamma)))) Z ∧
      gaussRegularLocalFactor g h p alpha beta gamma k1 a =
        Z *
          (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
            ((p : ℂ) ^ (-((1 / 2 : ℂ) + alpha))) *
          (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
            ((p : ℂ) ^ (-((1 / 2 : ℂ) + beta))) *
          (1 - (p : ℂ) ^ (-(1 + alpha + beta)))⁻¹ *
          symmetricSquareLocalFactor h p (1 + 2 * alpha) *
          symmetricSquareLocalFactor h p (1 + alpha + beta) *
          symmetricSquareLocalFactor h p (1 + 2 * beta) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hpS
    rw [badPrimes, Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_right 2 _, by have := g.one_le_q; simp [level]; omega⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨X, hXdef⟩ : ∃ X : ℂ, X = (p : ℂ) ^ (-(1 + alpha)) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℂ, Y = (p : ℂ) ^ (-(1 + beta)) := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℂ, u = (p : ℂ) ^ (-gamma) := ⟨_, rfl⟩
  have hw : (p : ℂ) ^ (-(2 * gamma)) = u ^ 2 := by
    rw [hudef, ← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  have hun : ‖u‖ = (p : ℝ) ^ (-gamma.re) := by
    rw [hudef, norm_prime_cpow_eq p hp]; simp
  have hu1 : ‖u‖ < 1 := by
    rw [hun]; exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hun]; positivity)
  have hu2 : ‖u ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg u]
  have hXp : ‖X‖ * p < 1 := by rw [hXdef]; exact norm_prime_cpow_mul_lt_one hp (by linarith)
  have hYp : ‖Y‖ * p < 1 := by rw [hYdef]; exact norm_prime_cpow_mul_lt_one hp (by linarith)
  -- the Hecke coefficients, the Gauss sums and the summand
  set lam : ℕ → ℂ := fun i => ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ) with hlam
  set G : ℕ → ℕ → ℂ := fun c b => quadraticGauss (k1 * ((p ^ c : ℕ) : ℤ) ^ 2) (p ^ b) with hGdef
  set f : ℕ × ℕ × ℕ → ℂ := fun q =>
    (lam q.1 * X ^ q.1) * (lam q.2.1 * Y ^ q.2.1) * ((u ^ 2) ^ q.2.2 * G q.2.2 (q.1 + q.2.1))
    with hfdef
  have hterm : ∀ q : ℕ × ℕ × ℕ,
      ((normalizedHeckeCoeff h (p ^ q.1) : ℝ) : ℂ) *
          ((normalizedHeckeCoeff h (p ^ q.2.1) : ℝ) : ℂ) *
          quadraticGauss (k1 * ((p ^ q.2.2 : ℕ) : ℤ) ^ 2) (p ^ q.1 * p ^ q.2.1) /
          ((((p ^ q.1 : ℕ) : ℂ) ^ (1 + alpha)) * (((p ^ q.2.1 : ℕ) : ℂ) ^ (1 + beta)) *
            (((p ^ q.2.2 : ℕ) : ℂ) ^ (2 * gamma))) = f q := by
    rintro ⟨i, j, c⟩
    simp only [hfdef, hlam, hGdef]
    rw [← pow_add, div_eq_mul_inv, mul_inv, mul_inv, inv_natCast_pow_cpow, inv_natCast_pow_cpow,
      inv_natCast_pow_cpow, hw, ← hXdef, ← hYdef]
    ring
  by_cases hpa : p ∣ a
  · refine ⟨(1 - (p : ℂ) ^ (-(2 * gamma)))⁻¹, ?_, by
      rw [gaussRegularLocalFactor, ite_eq_right hpS, ite_eq_left hpa]⟩
    rw [hw]
    have hinj : Function.Injective (fun c : ℕ => ((0 : ℕ), (0 : ℕ), c)) := by
      intro c c' hcc; simpa using hcc
    rw [← hinj.hasSum_iff]
    · refine (hasSum_geometric_of_norm_lt_one hu2).congr_fun fun c => ?_
      simp only [Function.comp_apply, ne_eq, not_true_eq_false, or_self, and_false, ite_false]
      refine (hterm ((0 : ℕ), (0 : ℕ), c)).trans ?_
      simp [hfdef, hlam, hGdef, ofReal_normalizedHeckeCoeff_one, quadraticGauss_one]
    · rintro ⟨i, j, c⟩ hq
      have : i ≠ 0 ∨ j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hq ⟨c, by simp [hc.1, hc.2]⟩
      simp [hpa, this]
  refine ⟨gaussLocalSeries h p alpha beta gamma k1, ?_, by
    rw [gaussRegularLocalFactor, ite_eq_right hpS, ite_eq_right hpa]⟩
  suffices hmain : HasSum f (gaussLocalSeries h p alpha beta gamma k1) by
    refine hmain.congr_fun fun q => ?_
    rw [ite_eq_right (fun hq => hpa hq.1)]
    exact hterm q
  set m0 : ℕ := padicValInt p k1 with hm0
  set eps : ℂ := kroneckerLocal (k1 / (p : ℤ) ^ m0) p with heps
  have hK : ∀ b, HasSum (fun c => (u ^ 2) ^ c * G c b) (gaussTailSum p m0 eps u b) :=
    hasSum_gaussTailSum hp m0 eps u hu0 hu2 G (fun c => by simp [hGdef, quadraticGauss_one])
      (fun c b hb => quadraticGauss_prime_pow hp hp2 hk1 c b hb)
  -- absolute convergence
  have hbound : ∀ q : ℕ × ℕ × ℕ, ‖f q‖ ≤ ((q.1 : ℝ) + 1) * (‖X‖ * p) ^ q.1 *
      (((q.2.1 : ℝ) + 1) * (‖Y‖ * p) ^ q.2.1 * ‖u ^ 2‖ ^ q.2.2) := by
    rintro ⟨i, j, c⟩
    have h1 : ‖lam i‖ ≤ (i : ℝ) + 1 := norm_normalizedHeckeCoeff_prime_pow_le hRP h hp i
    have h2 : ‖lam j‖ ≤ (j : ℝ) + 1 := norm_normalizedHeckeCoeff_prime_pow_le hRP h hp j
    have h3 : ‖G c (i + j)‖ ≤ (p : ℝ) ^ (i + j) :=
        norm_quadraticGauss_prime_pow_le hp hp2 hk1 c (i + j)
    calc ‖f (i, j, c)‖ =
          ‖lam i‖ * ‖X‖ ^ i * (‖lam j‖ * ‖Y‖ ^ j) * (‖u ^ 2‖ ^ c * ‖G c (i + j)‖) := by
          rw [hfdef]; simp only [norm_mul, norm_pow]
      _ ≤ ((i : ℝ) + 1) * ‖X‖ ^ i * (((j : ℝ) + 1) * ‖Y‖ ^ j) *
          (‖u ^ 2‖ ^ c * (p : ℝ) ^ (i + j)) := by gcongr
      _ = _ := by ring
  have hsumB : Summable (fun q : ℕ × ℕ × ℕ => ((q.1 : ℝ) + 1) * (‖X‖ * p) ^ q.1 *
      (((q.2.1 : ℝ) + 1) * (‖Y‖ * p) ^ q.2.1 * ‖u ^ 2‖ ^ q.2.2)) :=
    Summable.mul_of_nonneg (summable_succ_mul_geom (by positivity) hXp)
      (Summable.mul_of_nonneg (summable_succ_mul_geom (by positivity) hYp)
        (summable_geometric_of_lt_one (norm_nonneg _) hu2) (nonneg_of_forall fun _ => by positivity)
        (nonneg_of_forall fun _ => by positivity))
      (nonneg_of_forall fun _ => by positivity)
      (nonneg_of_forall fun _ => by positivity)
  have hfn : Summable (fun q => ‖f q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsumB
  have hf : Summable f := hfn.of_norm
  -- the sum over `c`, then along antidiagonals
  set A : ℕ × ℕ → ℂ := fun ij => (lam ij.1 * X ^ ij.1) * (lam ij.2 * Y ^ ij.2) with hAdef
  have hf' : Summable (fun q : (ℕ × ℕ) × ℕ => f (q.1.1, q.1.2, q.2)) :=
    (Equiv.summable_iff (f := f) (Equiv.prodAssoc ℕ ℕ ℕ)).mpr hf
  have hfib : ∀ ij : ℕ × ℕ,
      HasSum (fun c => f (ij.1, ij.2, c)) (A ij * gaussTailSum p m0 eps u (ij.1 + ij.2)) :=
    fun ij => (hK (ij.1 + ij.2)).mul_left (A ij)
  have h2 := hf'.hasSum.prod_fiberwise hfib
  have h3 : HasSum (fun n => pairCoeff h p X Y n * gaussTailSum p m0 eps u n)
      (∑' q : (ℕ × ℕ) × ℕ, f (q.1.1, q.1.2, q.2)) := by
    have h2' := (Equiv.hasSum_iff (f := fun ij => A ij * gaussTailSum p m0 eps u (ij.1 + ij.2))
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ))).mpr h2
    refine h2'.sigma fun n => ?_
    have hfin := hasSum_fintype (fun c : (Finset.antidiagonal n) =>
      ((fun ij : ℕ × ℕ => A ij * gaussTailSum p m0 eps u (ij.1 + ij.2)) ∘
        Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩)
    convert hfin using 1
    have he : ∀ x : Finset.antidiagonal n,
        Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, x⟩ = (x : ℕ × ℕ) := fun x => rfl
    simp only [Function.comp_apply, he]
    rw [Finset.sum_coe_sort (Finset.antidiagonal n)
      (fun ij => A ij * gaussTailSum p m0 eps u (ij.1 + ij.2)), pairCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal.mp hij]
  -- the series over `n`, split into parity parts
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = (p : ℂ) * u := ⟨_, rfl⟩
  have hτn : ‖τ‖ ≤ p := by
    rw [hτ, norm_mul, Complex.norm_natCast]
    nlinarith [norm_nonneg u, (show (0 : ℝ) ≤ p by positivity)]
  have hlt : ∀ Z : ℂ, ‖Z‖ * p < 1 → ‖Z * τ‖ < 1 ∧ ‖Z * -τ‖ < 1 := by
    intro Z hZ
    have : ‖Z‖ * ‖τ‖ ≤ ‖Z‖ * p := mul_le_mul_of_nonneg_left hτn (norm_nonneg _)
    exact ⟨by rw [norm_mul]; linarith, by rw [norm_mul, norm_neg]; linarith⟩
  have hPτ := hasSum_pairCoeff hRP h hp (hlt X hXp).1 (hlt Y hYp).1
  have hPτ' := hasSum_pairCoeff hRP h hp (hlt X hXp).2 (hlt Y hYp).2
  have hE := hasSum_parity (pairCoeff h p X Y) τ _ _ 0 hPτ hPτ'
  have hO := hasSum_parity (pairCoeff h p X Y) τ _ _ (m0 + 1) hPτ hPτ'
  have hP1 := hasSum_finset_ite (Finset.range (m0 + 1)) (fun n => pairCoeff h p X Y n *
    ((if Even n then ((Nat.totient (p ^ n) : ℕ) : ℂ) else 0) / (1 - u ^ 2)))
  have hE' := hasSum_finset_ite ((Finset.range (m0 + 1)).filter Even)
    (fun n => pairCoeff h p X Y n * τ ^ n)
  have hO' := hasSum_finset_ite ((Finset.range (m0 + 1)).filter (fun b => Odd (b + m0)))
    (fun n => pairCoeff h p X Y n * τ ^ n)
  have htot := (hP1.add
      ((hE.mul_left (gaussEvenCoeff p m0 u)).sub (hE'.mul_left (gaussEvenCoeff p m0 u)))).add
    ((hO.mul_left (gaussOddCoeff p m0 eps u)).sub (hO'.mul_left (gaussOddCoeff p m0 eps u)))
  have hpar : ∀ n, Even (n + (m0 + 1)) ↔ Odd (n + m0) := by
    intro n; rw [← add_assoc, Nat.even_add_one, Nat.not_even_iff_odd]
  have hV := htot.congr_fun (g := fun n => pairCoeff h p X Y n * gaussTailSum p m0 eps u n)
      fun n => by
    simp only [gaussTailSum, Finset.mem_filter, Finset.mem_range, add_zero, hpar]
    by_cases hn : n ≤ m0
    · have hn' : n < m0 + 1 := by omega
      simp only [hn, hn', ite_true, true_and]
      split_ifs <;> ring
    · have hn' : ¬ n < m0 + 1 := by omega
      simp only [hn, hn', ite_false, false_and]
      rw [← hτ]
      split_ifs <;> ring
  have hTV := h3.unique hV
  have hfV := (Equiv.hasSum_iff (f := f) (Equiv.prodAssoc ℕ ℕ ℕ)).mp (hTV ▸ hf'.hasSum)
  convert hfV using 1
  simp only [gaussLocalSeries, ite_eq_right hk1]
  rw [← hXdef, ← hYdef, ← hudef, hw, ← hτ, ← hm0, ← heps]
  simp only [← pairCoeff_eq_localPairCoeff]
  have hS0 : ∑ n ∈ Finset.range (m0 + 1), pairCoeff h p X Y n *
      ((if Even n then ((Nat.totient (p ^ n) : ℕ) : ℂ) else 0) / (1 - u ^ 2)) =
      (∑ n ∈ Finset.range (m0 + 1) with Even n,
        pairCoeff h p X Y n * ((Nat.totient (p ^ n) : ℕ) : ℂ)) / (1 - u ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hS0, gaussEvenCoeff, gaussOddCoeff, gaussOddWeight]
  ring

end AnalyticRankExpDecay
