module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.TypeStar

/-!
# Squarefree numbers in a coprime progression: sieve identities and Euler products

Arithmetic identities for counting squarefree `n ≤ N` with `(n, r) = 1` and `n ≡ a (mod Q)`:
the finite Möbius expansions `𝟙_{(m,n)=1} = ∑_{d ∣ (m,n)} μ(d)` and
`𝟙_{n squarefree} = ∑_{d² ∣ n} μ(d)`, the exact count of an integer residue class in an interval
(error at most one), and the Euler product of the coprime Möbius series
`∑_{(n, M) = 1} μ(n) n⁻² = ∏_{p ∤ M} (1 - p⁻²)` together with its uniform truncation error. The
counting theorems are in `AnalyticRankExpDecay.NumberTheory.Squarefree.WeightedProgressionCount`.

## Main definitions

* `coprimeSquarefreeDensity`: `d_Q = Q⁻¹ ∏_{p ∤ Q} (1 - p⁻²)`.
* `coprimeMoebiusTerm`: the coefficients `μ(n) n⁻² 𝟙_{(n, M) = 1}`.

## Main results

* `moebius_square_divisor_sum`: `∑_{d² ∣ n} μ(d) = 𝟙_{n squarefree}`.
* `coprimeMoebius_eulerProduct`, `coprimeMoebius_truncation`: the Euler product of the coprime
  Möbius series and its truncation error.
* `coprimeMoebius_totient_factors`: inserting the factors `p/(p+1)` for `p ∣ m`.
* `progression_interval_count_error`, `progression_multiples_count_error`: counts in a residue
  class have error at most one.
-/

@[expose] public section

noncomputable section

namespace AnalyticRankExpDecay.Squarefree

/-- The floor interval encodes exactly the original real endpoint convention. -/
theorem mem_floor_Ioc (A B : ℝ) (n : ℤ) :
    n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋ ↔ A < n ∧ (n : ℝ) ≤ B := by
  simp only [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

/-- Bezout's coefficient supplies a canonical inverse for any coprime natural number. -/
theorem gcdA_modEq_one (n Q : ℕ) (h : n.Coprime Q) :
    Int.ModEq Q ((n : ℤ) * Nat.gcdA n Q) 1 := by
  simpa [h.gcd_eq_one] using Int.gcd_a_modEq n Q

/-- The finite Möbius divisor sum is exactly the coprimality indicator. -/
theorem moebius_coprime_divisor_sum (r n : ℕ) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors, if d ∣ n then ArithmeticFunction.moebius d else 0) =
      if r.Coprime n then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  have he : r.divisors.filter (fun d => d ∣ n) = (r.gcd n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hg : r.gcd n ≠ 0 := by intro h; have := Nat.gcd_eq_zero_iff.mp h; tauto
    tauto
  rw [he, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Scaling the divisibility-restricted real interval by a positive integer. -/
theorem sum_floor_Ioc_multiples {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (d : ℕ) (hd : 0 < d) (A B : ℝ) :
    (∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, if (d : ℤ) ∣ n then f n else 0) =
      ∑ j ∈ Finset.Ioc ⌊A/d⌋ ⌊B/d⌋, f (d*j) := by
  rw [← Finset.sum_filter]
  symm
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  apply Finset.sum_bij (fun (j : ℤ) _ => (d : ℤ)*j)
  · intro j hj
    rw [mem_floor_Ioc] at hj
    apply Finset.mem_filter.mpr
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [mem_floor_Ioc]
    push_cast
    exact ⟨by nlinarith [(div_lt_iff₀ hdr).mp hj.1],
      by nlinarith [(le_div_iff₀ hdr).mp hj.2]⟩
  · intro j hj k hk he
    nlinarith
  · intro n hn
    obtain ⟨hn, j, rfl⟩ := Finset.mem_filter.mp hn
    refine ⟨j, ?_, rfl⟩
    rw [mem_floor_Ioc] at hn ⊢
    push_cast at hn
    exact ⟨(div_lt_iff₀ hdr).mpr (by nlinarith [hn.1]),
      (le_div_iff₀ hdr).mpr (by nlinarith [hn.2])⟩
  · intro j hj
    rfl

/-- Positive natural and positive integer interval sums have the same terms. -/
theorem sum_nat_Icc_eq_int_Ioc {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.Ioc 0 (N : ℤ), f n := by
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn j hj he
    exact_mod_cast he
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rfl

/-- An interval in one residue class is exactly an affine integer interval. -/
theorem sum_floor_Ioc_progression {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (Q : ℕ) (hQ : 0 < Q) (a : ℤ) (A B : ℝ) :
    (∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, if Int.ModEq Q n a then f n else 0) =
      ∑ j ∈ Finset.Ioc ⌊(A-a)/Q⌋ ⌊(B-a)/Q⌋, f (a+Q*j) := by
  rw [← Finset.sum_filter]
  symm
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply Finset.sum_bij (fun (j : ℤ) _ => a+(Q : ℤ)*j)
  · intro j hj
    rw [mem_floor_Ioc] at hj
    apply Finset.mem_filter.mpr
    constructor
    · rw [mem_floor_Ioc]
      push_cast
      exact ⟨by nlinarith [(div_lt_iff₀ hQr).mp hj.1],
        by nlinarith [(le_div_iff₀ hQr).mp hj.2]⟩
    · exact (Int.modEq_iff_add_fac.mpr ⟨j, rfl⟩).symm
  · intro j hj k hk he
    nlinarith
  · intro n hn
    obtain ⟨hn, hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨j, rfl⟩ := Int.modEq_iff_add_fac.mp hc.symm
    refine ⟨j, ?_, rfl⟩
    rw [mem_floor_Ioc] at hn ⊢
    push_cast at hn
    exact ⟨(div_lt_iff₀ hQr).mpr (by nlinarith [hn.1]),
      (le_div_iff₀ hQr).mpr (by nlinarith [hn.2])⟩
  · intro j hj
    rfl

/-- The positive natural interval is the shifted natural range. -/
theorem sum_nat_Icc_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ j ∈ Finset.range N, f (j+1) := by
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => j+1)
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  · intro j hj k hk he
    omega
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact ⟨n-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

/-- The largest square divisor of a nonzero natural number, encoded by its root. -/
theorem exists_square_divisor_kernel (n : ℕ) (hn : n ≠ 0) :
    ∃ b : ℕ, b ≠ 0 ∧ ∀ h : ℕ, h ^ 2 ∣ n ↔ h ∣ b := by
  let f : ℕ →₀ ℕ := n.factorization.mapRange (fun a => a / 2) (by decide)
  have hf : f ≤ n.factorization := by
    intro p
    exact Nat.div_le_self _ _
  let b := f.prod fun p a => p ^ a
  have hbd : b ∣ n := Nat.prod_pow_dvd_of_le_factorization hf
  have hb : b ≠ 0 := ne_zero_of_dvd_ne_zero hn hbd
  have hbf : b.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hf
  refine ⟨b, hb, fun h => ?_⟩
  by_cases hh : h = 0
  · simp [hh, hn, hb]
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hh) hn,
    ← Nat.factorization_le_iff_dvd hh hb, Nat.factorization_pow, hbf]
  change (∀ p, 2 * h.factorization p ≤ n.factorization p) ↔
    ∀ p, h.factorization p ≤ n.factorization p / 2
  constructor <;> intro h p <;> specialize h p <;> omega

theorem squarefree_iff_square_divisor_kernel_one {n b : ℕ} (hb : b ≠ 0)
    (hkernel : ∀ h : ℕ, h ^ 2 ∣ n ↔ h ∣ b) : Squarefree n ↔ b = 1 := by
  constructor
  · intro hsq
    exact Nat.isUnit_iff.mp (hsq b (by simpa [pow_two] using (hkernel b).mpr dvd_rfl))
  · rintro rfl h hh
    have : h ∣ 1 := (hkernel h).mp (by simpa [pow_two] using hh)
    exact isUnit_of_dvd_one this

theorem moebius_square_divisor_sum (n : ℕ) (hn : 0 < n) :
    ArithmeticFunction.moebius n ^ 2 =
      ∑ h ∈ n.divisors.filter (fun h => h ^ 2 ∣ n), ArithmeticFunction.moebius h := by
  obtain ⟨b, hb, hkernel⟩ := exists_square_divisor_kernel n hn.ne'
  have hs : n.divisors.filter (fun h => h ^ 2 ∣ n) = b.divisors := by
    ext h
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hh⟩
      exact ⟨(hkernel h).mp hh, hb⟩
    · rintro ⟨hh, _⟩
      have hh2 := (hkernel h).mpr hh
      exact ⟨⟨(dvd_pow_self h (by decide : 2 ≠ 0)).trans hh2, hn.ne'⟩, hh2⟩
  rw [hs, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  simp only [ArithmeticFunction.moebius_sq, squarefree_iff_square_divisor_kernel_one hb hkernel]

theorem moebius_square_divisor_sum_Icc {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    ArithmeticFunction.moebius n ^ 2 =
      ∑ h ∈ Finset.Icc 1 N, if h ^ 2 ∣ n then ArithmeticFunction.moebius h else 0 := by
  rw [moebius_square_divisor_sum n hn, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hh⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, (Nat.le_of_dvd hn hd).trans hnN⟩, hh⟩
    · rintro ⟨⟨_, _⟩, hh⟩
      exact ⟨⟨(dvd_pow_self h (by decide : 2 ≠ 0)).trans hh, hn.ne'⟩, hh⟩
  · intros
    rfl

theorem sum_Icc_multiples {A : Type*} [AddCommMonoid A] (F : ℕ → A)
    (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Finset.Icc 1 N, if d ∣ n then F n else 0) =
      ∑ v ∈ Finset.Icc 1 (N / d), F (d * v) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun v _ => d * v)
  · intro v hv
    obtain ⟨hv0, hvN⟩ := Finset.mem_Icc.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hv0, ?_⟩, dvd_mul_right _ _⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hvN
  · intro v hv w hw he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hnI, d, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hnI
    refine ⟨d, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hn0, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hnN)
  · intros
    rfl

theorem sum_moebius_sq_smul {A : Type*} [AddCommGroup A] (F : ℕ → A) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n ^ 2) • F n) =
      ∑ h ∈ Finset.Icc 1 N, ArithmeticFunction.moebius h •
        ∑ v ∈ Finset.Icc 1 (N / h ^ 2), F (h ^ 2 * v) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 N,
        if h ^ 2 ∣ n then ArithmeticFunction.moebius h • F n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hn
      rw [moebius_square_divisor_sum_Icc hn0 hnN, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro h hh
      split_ifs <;> simp
    _ = ∑ h ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if h ^ 2 ∣ n then ArithmeticFunction.moebius h • F n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [sum_Icc_multiples _ _ _ (pow_pos (Finset.mem_Icc.mp hh).1 _), Finset.smul_sum]

theorem sum_squarefree_Icc {A : Type*} [AddCommGroup A] (F : ℕ → A) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter Squarefree, F n) =
      ∑ h ∈ Finset.Icc 1 N, ArithmeticFunction.moebius h •
        ∑ v ∈ Finset.Icc 1 (N / h ^ 2), F (h ^ 2 * v) := by
  rw [← sum_moebius_sq_smul]
  simp only [ArithmeticFunction.moebius_sq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp

/-- An integer is a unit modulo `Q` exactly when its absolute value is coprime to `Q`. -/
theorem isUnit_intCast_iff_coprime (a : ℤ) (Q : ℕ) :
    IsUnit (a : ZMod Q) ↔ a.natAbs.Coprime Q := by
  cases a with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n Q
  | negSucc n =>
    have he : ((Int.negSucc n : ℤ) : ZMod Q) = -((n + 1 : ℕ) : ZMod Q) := by simp
    rw [he]
    change IsUnit (-((n + 1 : ℕ) : ZMod Q)) ↔ (n + 1).Coprime Q
    constructor
    · intro hu
      exact (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu.neg)
    · intro hc
      exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).neg

/-- A square factor in a unit progression is necessarily coprime to the modulus. -/
theorem square_factor_coprime_of_modEq (Q h v : ℕ) (a : ℤ)
    (ha : a.natAbs.Coprime Q) (hv : Int.ModEq Q ((h : ℤ) ^ 2 * v) a) :
    h.Coprime Q := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ Q).mpr hv
  push_cast at he
  have hu : IsUnit (((h : ZMod Q) ^ 2) * v) := by
    rw [he]
    exact (isUnit_intCast_iff_coprime a Q).mpr ha
  have hh : IsUnit ((h : ZMod Q) ^ 2) := isUnit_of_mul_isUnit_left hu
  rw [pow_two] at hh
  exact (ZMod.isUnit_iff_coprime h Q).mp (isUnit_of_mul_isUnit_left hh)

/-- Multiplication by a chosen inverse transports a square-factor progression. -/
theorem square_factor_modEq_iff (Q h : ℕ) (a b v : ℤ)
    (hb : Int.ModEq Q ((h : ℤ) ^ 2 * b) 1) :
    Int.ModEq Q ((h : ℤ) ^ 2 * v) a ↔ Int.ModEq Q v (a * b) := by
  have hu := (ZMod.intCast_eq_intCast_iff _ _ Q).mpr hb
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at hu
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  constructor
  · intro hv
    calc
      (v : ZMod Q) = ((h : ZMod Q) ^ 2 * b) * v := by rw [hu, one_mul]
      _ = ((h : ZMod Q) ^ 2 * v) * b := by ring
      _ = (a : ZMod Q) * b := by rw [hv]
  · intro hv
    rw [hv]
    calc
      (h : ZMod Q) ^ 2 * ((a : ZMod Q) * b) = (a : ZMod Q) * ((h : ZMod Q) ^ 2 * b) := by ring
      _ = (a : ZMod Q) := by rw [hu, mul_one]

/-- The squarefree progression density `Q⁻¹ ∏_{p ∤ Q} (1 - p⁻²)`, written as a product over all
primes with factor `1` at the primes dividing `Q`. -/
def coprimeSquarefreeDensity (Q : ℕ) : ℝ :=
  (Q : ℝ)⁻¹ * ∏' p : Nat.Primes, if (p : ℕ) ∣ Q then 1 else 1 - (p : ℝ)⁻¹ ^ 2

/-- The coprime-restricted Möbius coefficient in the zero-frequency series. -/
def coprimeMoebiusTerm (M n : ℕ) : ℝ :=
  if n.Coprime M then (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 else 0

theorem coprimeMoebiusTerm_zero (M : ℕ) : coprimeMoebiusTerm M 0 = 0 := by
  simp [coprimeMoebiusTerm]

theorem coprimeMoebiusTerm_one (M : ℕ) : coprimeMoebiusTerm M 1 = 1 := by
  simp [coprimeMoebiusTerm]

/-- These coefficients are multiplicative on coprime arguments. -/
theorem coprimeMoebiusTerm_mul (M m n : ℕ) (hc : m.Coprime n) :
    coprimeMoebiusTerm M (m * n) = coprimeMoebiusTerm M m * coprimeMoebiusTerm M n := by
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  simp only [coprimeMoebiusTerm, Nat.coprime_mul_iff_left, hm, Int.cast_mul, Nat.cast_mul,
    mul_pow]
  split_ifs <;> solve | ring | tauto

/-- The absolute coefficients are bounded by the convergent square reciprocal series. -/
theorem norm_coprimeMoebiusTerm_le (M n : ℕ) :
    ‖coprimeMoebiusTerm M n‖ ≤ (n : ℝ)⁻¹ ^ 2 := by
  rw [coprimeMoebiusTerm]
  split_ifs
  · rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
      simp [h, norm_div, norm_pow, inv_pow, one_div]
  · simp

/-- Absolute convergence does not require any restriction on the modulus. -/
theorem summable_norm_coprimeMoebiusTerm (M : ℕ) :
    Summable (fun n => ‖coprimeMoebiusTerm M n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coprimeMoebiusTerm_le M)
  simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))

/-- Every local Möbius Euler series has only its constant and linear terms. -/
theorem coprimeMoebiusTerm_prime_series (M p : ℕ) (hp : p.Prime) :
    (∑' e : ℕ, coprimeMoebiusTerm M (p ^ e)) =
      if p ∣ M then 1 else 1 - (p : ℝ)⁻¹ ^ 2 := by
  have hs : (∑' e : ℕ, coprimeMoebiusTerm M (p ^ e)) =
      ∑ e ∈ Finset.range 2, coprimeMoebiusTerm M (p ^ e) := by
    apply tsum_eq_sum
    intro e he
    have he2 : 2 ≤ e := by simp only [Finset.mem_range] at he; omega
    have hmu : ArithmeticFunction.moebius (p ^ e) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    simp [coprimeMoebiusTerm, hmu]
  rw [hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    coprimeMoebiusTerm_one, zero_add]
  rw [coprimeMoebiusTerm, ArithmeticFunction.moebius_apply_prime hp]
  simp only [hp.coprime_iff_not_dvd]
  by_cases hd : p ∣ M <;> simp [hd, inv_pow, div_eq_mul_inv, sub_eq_add_neg]

/-- The exact Euler product for the coprime Möbius series. -/
theorem coprimeMoebius_eulerProduct (M : ℕ) :
    (∑' n : ℕ, coprimeMoebiusTerm M n) =
      ∏' p : Nat.Primes, if (p : ℕ) ∣ M then 1 else 1 - (p : ℝ)⁻¹ ^ 2 := by
  have h := EulerProduct.eulerProduct_tprod (coprimeMoebiusTerm_one M)
    (fun {m n} hc => coprimeMoebiusTerm_mul M m n hc)
    (summable_norm_coprimeMoebiusTerm M) (coprimeMoebiusTerm_zero M)
  calc
    _ = ∏' p : Nat.Primes, ∑' e : ℕ, coprimeMoebiusTerm M ((p : ℕ) ^ e) := h.symm
    _ = _ := tprod_congr fun p => coprimeMoebiusTerm_prime_series M p p.2

/-- The reciprocal square is bounded by an adjacent reciprocal difference. -/
theorem reciprocal_square_le_difference {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ^ 2 ≤ x⁻¹ - (x + 1)⁻¹ := by
  have hx1 : 0 < x + 1 := by linarith
  field_simp
  nlinarith

/-- A finite reciprocal-square tail, with its terminal correction retained. -/
theorem sum_reciprocal_square_tail_le (H N : ℕ) (hH : 0 < H) :
    (∑ n ∈ Finset.range N, ((n + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2) ≤
      (H : ℝ)⁻¹ - ((H + N : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < ((H + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + N)
    have ht := reciprocal_square_le_difference hpos
    push_cast at ht ⊢ ih
    have ht' : ((N : ℝ) + ((H : ℝ) + 1))⁻¹ ^ 2 ≤
        ((H : ℝ) + N)⁻¹ - ((H : ℝ) + (N + 1))⁻¹ := by
      simpa only [add_assoc, add_comm, add_left_comm] using ht
    linarith

/-- The infinite reciprocal-square tail beyond a positive integer is at most its reciprocal. -/
theorem tsum_reciprocal_square_tail_le (H : ℕ) (hH : 0 < H) :
    (∑' n : ℕ, ((n + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2) ≤ (H : ℝ)⁻¹ := by
  have hs : Summable (fun n : ℕ => (n : ℝ)⁻¹ ^ 2) := by
    simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  apply ((summable_nat_add_iff (H + 1)).mpr hs).tsum_le_of_sum_range_le
  intro N
  exact (sum_reciprocal_square_tail_le H N hH).trans
    (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- Uniform truncation error for the coprime Möbius Euler product. -/
theorem coprimeMoebius_truncation (M H : ℕ) (hH : 0 < H) :
    ‖(∑' n : ℕ, coprimeMoebiusTerm M n) -
      ∑ n ∈ Finset.range (H + 1), coprimeMoebiusTerm M n‖ ≤ (H : ℝ)⁻¹ := by
  have hs := summable_norm_coprimeMoebiusTerm M
  have he := hs.of_norm.sum_add_tsum_nat_add (H + 1)
  rw [← he, add_sub_cancel_left]
  have htail : Summable (fun n : ℕ => ‖coprimeMoebiusTerm M (n + (H + 1))‖) :=
    (summable_nat_add_iff (f := fun n => ‖coprimeMoebiusTerm M n‖) (H + 1)).mpr hs
  apply (norm_tsum_le_tsum_norm (f := fun n : ℕ => coprimeMoebiusTerm M (n + (H + 1))) htail).trans
  apply le_trans _ (tsum_reciprocal_square_tail_le H hH)
  apply Summable.tsum_le_tsum
  · intro n
    exact norm_coprimeMoebiusTerm_le M _
  · exact (summable_nat_add_iff (f := fun n => ‖coprimeMoebiusTerm M n‖) (H + 1)).mpr hs
  · apply (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹ ^ 2) (H + 1)).mpr
    simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))

/-- The squarefree Euler factors form a convergent infinite product. -/
theorem multipliable_squarefree_factors (M : ℕ) :
    Multipliable (fun p : Nat.Primes => if (p : ℕ) ∣ M then (1 : ℝ)
      else 1 - (p : ℝ)⁻¹ ^ 2) := by
  have h := (EulerProduct.eulerProduct_hasProd (coprimeMoebiusTerm_one M)
    (fun {m n} hc => coprimeMoebiusTerm_mul M m n hc)
    (summable_norm_coprimeMoebiusTerm M) (coprimeMoebiusTerm_zero M)).multipliable
  exact h.congr (fun p => coprimeMoebiusTerm_prime_series M p p.2)

/-- A product over the prime subtype reduces to the ordinary finite prime-factor set. -/
theorem tprod_prime_divisors (m : ℕ) (hm : m ≠ 0) (w : ℕ → ℝ) :
    (∏' p : Nat.Primes, if (p : ℕ) ∣ m then w p else 1) =
      ∏ p ∈ m.primeFactors, w p := by
  classical
  let S : Finset Nat.Primes := m.primeFactors.subtype Nat.Prime
  rw [tprod_eq_prod (s := S) (fun p hp => by
    have hn : ¬(p : ℕ) ∣ m := by
      intro hd
      exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, hm⟩))
    simp only [ite_eq_right hn])]
  apply Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ))
  · intro p hp
    exact Finset.mem_subtype.mp hp
  · intro p hp q hq he
    exact Subtype.ext he
  · intro p hp
    exact ⟨⟨p, (Nat.mem_primeFactors.mp hp).1⟩, Finset.mem_subtype.mpr hp, rfl⟩
  · intro p hp
    simp only [ite_eq_left (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hp)).2.1]

/-- Removing coprime local factors from the absolutely convergent Möbius series. -/
theorem coprimeMoebius_local_factors (Q m : ℕ) (hm : m ≠ 0) (hc : Q.Coprime m) :
    (∑' n : ℕ, coprimeMoebiusTerm (Q*m) n) =
      (∑' n : ℕ, coprimeMoebiusTerm Q n) *
        ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ := by
  classical
  let w : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) ∣ m then (1 - (p : ℝ)⁻¹ ^ 2)⁻¹ else 1
  have hw : Multipliable w := by
    apply multipliable_of_hasFiniteMulSupport
    apply (m.primeFactors.subtype Nat.Prime).finite_toSet.subset
    intro p hp
    change w p ≠ 1 at hp
    by_contra hn
    have hd : ¬(p : ℕ) ∣ m := by
      intro hd
      exact hn (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, hm⟩))
    exact hp (ite_eq_right hd)
  rw [coprimeMoebius_eulerProduct, coprimeMoebius_eulerProduct,
    ← tprod_prime_divisors m hm (fun p => (1 - (p : ℝ)⁻¹ ^ 2)⁻¹),
    ← (multipliable_squarefree_factors Q).tprod_mul hw]
  apply tprod_congr
  intro p
  have hpgt : 1 < (p : ℝ) := by exact_mod_cast p.2.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hfactor : 1 - (p : ℝ)⁻¹ ^ 2 ≠ 0 := by
    have hsq : (p : ℝ)^2 ≠ 1 := by nlinarith
    intro hz
    have hi : ((p : ℝ)^2)⁻¹ = 1 := by
      simpa only [inv_pow] using (sub_eq_zero.mp hz).symm
    exact hsq (inv_eq_one.mp hi)
  by_cases hd : (p : ℕ) ∣ m
  · have hn : ¬(p : ℕ) ∣ Q := by
      intro hdQ
      have h1 : (p : ℕ) ∣ 1 := by
        simpa [hc.gcd_eq_one] using Nat.dvd_gcd hdQ hd
      exact p.2.not_dvd_one h1
    simp only [w, p.2.dvd_mul, hd, hn, or_true, ite_true, ite_false]
    exact (mul_inv_cancel₀ hfactor).symm
  · simp [w, p.2.dvd_mul, hd]

/-- Combining squarefree removal with the integer zero-mode factor. -/
theorem coprimeMoebius_totient_factors (Q m : ℕ) (hm : m ≠ 0) (hc : Q.Coprime m) :
    (∑' n : ℕ, coprimeMoebiusTerm (Q*m) n) *
        (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∑' n : ℕ, coprimeMoebiusTerm Q n) *
        ∏ p ∈ m.primeFactors, ((p : ℝ) / (p + 1)) := by
  rw [coprimeMoebius_local_factors Q m hm hc, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hpgt : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
  have hfac : (p : ℝ)^2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- An integer interval differs in length from its real interval by at most one. -/
theorem floor_interval_count_error (A B : ℝ) (hAB : A ≤ B) :
    |((Finset.Ioc ⌊A⌋ ⌊B⌋).card : ℝ) - (B-A)| ≤ 1 := by
  have hfloor : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
  have he : ((Finset.Ioc ⌊A⌋ ⌊B⌋).card : ℝ) = (⌊B⌋ : ℝ)-(⌊A⌋ : ℝ) := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hfloor)
  rw [he, abs_le]
  have ha := Int.floor_le A
  have hb := Int.floor_le B
  have ha' := Int.lt_floor_add_one A
  have hb' := Int.lt_floor_add_one B
  constructor <;> linarith

/-- The count in one integer residue class has error at most one, uniformly in endpoints. -/
theorem progression_interval_count_error (Q : ℕ) (hQ : 0 < Q) (a : ℤ)
    (A B : ℝ) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, if Int.ModEq Q n a then (1 : ℝ) else 0) -
      (B-A)/Q| ≤ 1 := by
  rw [sum_floor_Ioc_progression (fun _ => (1 : ℝ)) Q hQ a A B]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have he : (B-(a : ℝ))/Q - (A-(a : ℝ))/Q = (B-A)/Q := by ring
  rw [← he]
  apply floor_interval_count_error
  gcongr

/-- An invertible factor transports an integer congruence using its Bezout inverse. -/
theorem factor_modEq_iff (Q d : ℕ) (hd : d.Coprime Q) (a v : ℤ) :
    Int.ModEq Q ((d : ℤ)*v) a ↔ Int.ModEq Q v (a*Nat.gcdA d Q) := by
  have hu := (ZMod.intCast_eq_intCast_iff _ _ Q).mpr (gcdA_modEq_one d Q hd)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_one] at hu
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast]
  constructor
  · intro hv
    calc
      (v : ZMod Q) = ((d : ZMod Q)*Nat.gcdA d Q)*v := by rw [hu, one_mul]
      _ = ((d : ZMod Q)*v)*Nat.gcdA d Q := by ring
      _ = (a : ZMod Q)*Nat.gcdA d Q := by rw [hv]
  · intro hv
    rw [hv]
    calc
      (d : ZMod Q)*((a : ZMod Q)*Nat.gcdA d Q) =
        ((d : ZMod Q)*Nat.gcdA d Q)*a := by ring
      _ = (a : ZMod Q) := by rw [hu, one_mul]

/-- Counting multiples in a coprime residue class has error at most one. -/
theorem progression_multiples_count_error (Q d : ℕ) (hQ : 0 < Q) (hd : 0 < d)
    (hc : d.Coprime Q) (a : ℤ) (A B : ℝ) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋,
      if (d : ℤ) ∣ n then (if Int.ModEq Q n a then (1 : ℝ) else 0) else 0) -
      (B-A)/((Q : ℝ)*d)| ≤ 1 := by
  rw [sum_floor_Ioc_multiples (fun n => if Int.ModEq Q n a then (1 : ℝ) else 0) d hd A B]
  simp only [factor_modEq_iff Q d hc]
  have h := progression_interval_count_error Q hQ (a*Nat.gcdA d Q) (A/d) (B/d) (by gcongr)
  have he : (B/(d : ℝ)-A/d)/Q = (B-A)/((Q : ℝ)*d) := by ring
  rwa [he] at h

/-- Exact real-valued inclusion-exclusion in a residue-class interval. -/
theorem coprime_progression_count_expansion (r Q : ℕ) (hr : r ≠ 0) (a : ℤ)
    (A B : ℝ) :
    (∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋,
      if r.Coprime n.natAbs ∧ Int.ModEq Q n a then (1 : ℝ) else 0) =
    ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
      ∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋,
        if (d : ℤ) ∣ n then (if Int.ModEq Q n a then (1 : ℝ) else 0) else 0 := by
  have he (n : ℤ) : (∑ d ∈ r.divisors,
      if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if r.Coprime n.natAbs then (1 : ℝ) else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (moebius_coprime_divisor_sum r n.natAbs hr)
    push_cast at h
    simpa only [Int.natCast_dvd, Int.natAbs_natCast] using h
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hmod : Int.ModEq Q n a
  · simp only [hmod, and_true, ite_true, mul_ite, mul_one, mul_zero]
    exact (he n).symm
  · simp [hmod]

/-- Inclusion-exclusion gives a divisor-mass error uniform in both interval endpoints. -/
theorem coprime_progression_count_error (r Q : ℕ) (hr : r ≠ 0) (hQ : 0 < Q)
    (hc : r.Coprime Q) (a : ℤ) (A B : ℝ) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋,
      if r.Coprime n.natAbs ∧ Int.ModEq Q n a then (1 : ℝ) else 0) -
      ((B-A)/Q) * ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ)/d| ≤
      ∑ d ∈ r.divisors, |(ArithmeticFunction.moebius d : ℝ)| := by
  rw [coprime_progression_count_expansion r Q hr a A B, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdc : d.Coprime Q := hc.of_dvd_left (Nat.dvd_of_mem_divisors hd)
  have he (x : ℝ) : (ArithmeticFunction.moebius d : ℝ)*x -
      ((B-A)/Q)*((ArithmeticFunction.moebius d : ℝ)/d) =
      (ArithmeticFunction.moebius d : ℝ) * (x-(B-A)/((Q : ℝ)*d)) := by ring
  rw [he, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (progression_multiples_count_error Q d hQ hd0 hdc a A B hAB) (abs_nonneg _)

/-- Möbius inversion identifies the reciprocal divisor coefficient with the totient ratio. -/
theorem sum_moebius_divisors_div (r : ℕ) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ)/d) = (r.totient : ℝ)/r := by
  have hsum : ∀ (n : ℕ), n > 0 → (∑ d ∈ n.divisors, (d.totient : ℝ)) = (n : ℝ) := by
    intro n hn
    exact_mod_cast Nat.sum_totient n
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) r (Nat.pos_of_ne_zero hr)
  rw [Nat.sum_divisorsAntidiagonal (fun d e => (ArithmeticFunction.moebius d : ℝ)*(e : ℝ))] at h
  have he : (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ)*((r/d : ℕ) : ℝ)) =
      (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ)/d) * r := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
    ring
  rw [he] at h
  exact (eq_div_iff (by exact_mod_cast hr)).mpr h

/-- The reciprocal Möbius divisor sum is the finite Euler density. -/
theorem sum_moebius_divisors_div_eq_prod (r : ℕ) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ)/d) =
      ∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹) := by
  rw [sum_moebius_divisors_div r hr]
  have h := Nat.totient_eq_mul_prod_factors r
  have hreal : (r.totient : ℝ) = (r : ℝ)*∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹) := by
    have h' := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at h'
    exact h'
  rw [hreal]
  field_simp

/-- Pairing small and large divisors bounds their number by twice the integer square root. -/
theorem card_divisors_le_two_sqrt (n : ℕ) : n.divisors.card ≤ 2*Nat.sqrt n := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let lo := n.divisors.filter (fun d => d ≤ Nat.sqrt n)
  let hi := n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt n)
  have hlo : lo.card ≤ Nat.sqrt n := by
    calc
      lo.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card (by
        intro d hd
        obtain ⟨hd, hl⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hl⟩)
      _ = Nat.sqrt n := by simp
  have hhi : hi.card ≤ lo.card := by
    apply Finset.card_le_card_of_injOn (fun d => n/d)
    · intro d hd
      obtain ⟨hd, hl⟩ := Finset.mem_filter.mp hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdd := Nat.dvd_of_mem_divisors hd
      have hq : n/d < d := (Nat.div_lt_iff_lt_mul hd0).mpr (Nat.sqrt_lt.mp (by omega))
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdd, hn⟩, Nat.le_sqrt.mpr ?_⟩
      calc
        n/d*(n/d) ≤ n/d*d := Nat.mul_le_mul_left _ hq.le
        _ = n := Nat.div_mul_cancel hdd
    · intro d hd e he hde
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hn
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)).mp hde
  have he : lo.card+hi.card = n.divisors.card := Finset.card_filter_add_card_filter_not ..
  omega

/-- The total Möbius divisor mass has a square-root bound. -/
theorem moebius_divisor_mass_le_two_sqrt (n : ℕ) :
    (∑ d ∈ n.divisors, |(ArithmeticFunction.moebius d : ℝ)|) ≤ 2*Real.sqrt n := by
  calc
    _ ≤ ∑ d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum (fun d hd => by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (2*Nat.sqrt n : ℕ) := by exact_mod_cast Squarefree.card_divisors_le_two_sqrt n
    _ ≤ 2*Real.sqrt n := by
      push_cast
      gcongr
      apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      exact_mod_cast Nat.sqrt_le' n


end AnalyticRankExpDecay.Squarefree

end

end
