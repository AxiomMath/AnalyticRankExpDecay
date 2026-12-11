module -- shake: keep-all

public import AnalyticRankExpDecay.SecondMoment.Defs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.Lemma
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divisor counts and smooth divisor sums

The divisor function `d₂(n)` counts the divisors of `n`, and the smooth divisor sums
`∑ d₂(b) (1 + log b)^A b^{-1/2}` over the `S`-units `b` converge (by the Euler product over the
finitely many primes of `S`).

## Main results

* `divisorFunction_two_eq_card_divisors`: `d₂(n) = #divisors(n)`.
* `summable_divisorFunction_smooth`: `∑_{b S-smooth} d₂(b) (1 + log b)^A b^{-1/2} < ∞`.
-/

@[expose] public section

open NumberField IsDedekindDomain

open scoped BigOperators

namespace AnalyticRankExpDecay

/-- `d₂(n) = #divisors(n)`: the two-variable divisor function counts the divisors of `n`. -/
lemma divisorFunction_two_eq_card_divisors (n : ℕ) (hn : n ≠ 0) :
    divisorFunction 2 n = n.divisors.card := by
  classical
  unfold divisorFunction
  rw [ite_eq_right hn]
  let s : Finset (Fin 2 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 2 => Finset.Icc 1 n)).filter (fun a => ∏ i : Fin 2, a i = n)
  let t : Finset ℕ := n.divisors
  have hmem_s (a : Fin 2 → ℕ) :
      a ∈ s ↔ 1 ≤ a 0 ∧ a 0 ≤ n ∧ 1 ≤ a 1 ∧ a 1 ≤ n ∧ a 0 * a 1 = n := by
    simp [s, Finset.mem_filter, Fintype.mem_piFinset, Fin.prod_univ_two, Finset.mem_Icc, and_assoc]
  have hbij : s.card = t.card := by
    refine Finset.card_bij (fun (a : Fin 2 → ℕ) (_ : a ∈ s) => a 0) ?_ ?_ ?_
    · intro a ha
      change a 0 ∈ n.divisors
      rw [Nat.mem_divisors]
      constructor
      · exact ⟨a 1, ((hmem_s a).mp ha).2.2.2.2 |>.symm⟩
      · exact hn
    · intro a₁ ha₁ a₂ ha₂ h0
      funext i
      fin_cases i
      · exact h0
      · have h₁ : 1 ≤ a₁ 0 := ((hmem_s a₁).mp ha₁).1
        have h₂ : 1 ≤ a₂ 0 := ((hmem_s a₂).mp ha₂).1
        have hprod₁ : a₁ 0 * a₁ 1 = n := ((hmem_s a₁).mp ha₁).2.2.2.2
        have hprod₂ : a₂ 0 * a₂ 1 = n := ((hmem_s a₂).mp ha₂).2.2.2.2
        have hmul : a₁ 0 * a₁ 1 = a₂ 0 * a₂ 1 := by rw [hprod₁, hprod₂]
        have hmul' : a₁ 0 * a₁ 1 = a₁ 0 * a₂ 1 := by simpa [h0] using hmul
        exact Nat.mul_left_cancel (by omega) hmul'
    · intro d hd
      change d ∈ n.divisors at hd
      rw [Nat.mem_divisors] at hd
      rcases hd with ⟨hdiv, hn0⟩
      let a : Fin 2 → ℕ := fun i => if i = 0 then d else n / d
      refine ⟨a, ?_, ?_⟩
      · rw [hmem_s a]
        have hd0 : d ≠ 0 := by
          intro hd0
          subst d
          exact hn0 (zero_dvd_iff.mp hdiv)
        have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
        have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdiv
        have hqpos : 0 < n / d := by
          have hq0 : n / d ≠ 0 := by
            intro hq
            have : n = d * (n / d) := (Nat.mul_div_cancel' hdiv).symm
            exact hn0 (by simpa [hq] using this)
          exact Nat.pos_of_ne_zero hq0
        constructor
        · simpa [a] using hd1
        constructor
        · simpa [a] using hdn
        constructor
        · simpa [a] using (Nat.succ_le_of_lt hqpos)
        constructor
        · simpa [a] using (Nat.div_le_self n d)
        · simpa [a] using (Nat.mul_div_cancel' hdiv)
      · simp [a]
  simpa [s, t] using hbij

/-- `d₂(p^n) = n + 1` at a prime power. -/
private lemma divisorFunction_two_prime_pow (p : ℕ) (hp : p.Prime) (n : ℕ) :
    divisorFunction 2 (p ^ n) = n + 1 := by
  rw [divisorFunction_two_eq_card_divisors (p ^ n) (pow_ne_zero n hp.ne_zero)]
  rw [Nat.divisors_prime_pow hp n]
  simp

/-- For `A ≥ 0` there is a constant `C` with `(1 + log m)^A ≤ C · m^(1/16)` for every `m ≥ 1`
(logs grow slower than every positive power). -/
private lemma log_pow_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (1 + Real.log (m : ℝ)) ^ A ≤ C * (m : ℝ) ^ (1 / 16 : ℝ) := by
  let ε : ℝ := 1 / (16 * (A + 1))
  let C : ℝ := (16 * (A + 1) + 1) ^ A
  have hA1 : 0 < A + 1 := by nlinarith
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hCpos : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg (by nlinarith) A
  have hAε : ε * A ≤ 1 / 16 := by
    dsimp [ε]
    field_simp [hA1.ne']
    nlinarith
  refine ⟨C, hCpos, ?_⟩
  intro m hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmε : 1 ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 (le_of_lt hε)
  have hlog' : Real.log (m : ℝ) ≤ 16 * (A + 1) * (m : ℝ) ^ ε := by
    calc
      Real.log (m : ℝ) ≤ (m : ℝ) ^ ε / ε := Real.log_natCast_le_rpow_div m hε
      _ = 16 * (A + 1) * (m : ℝ) ^ ε := by
        dsimp [ε]
        field_simp [hA1.ne']
  have hsum : 1 + Real.log (m : ℝ) ≤ (16 * (A + 1) + 1) * (m : ℝ) ^ ε := by
    calc
      1 + Real.log (m : ℝ) ≤ 1 + 16 * (A + 1) * (m : ℝ) ^ ε := by linarith [hlog']
      _ ≤ 16 * (A + 1) * (m : ℝ) ^ ε + (m : ℝ) ^ ε := by linarith [hmε]
      _ = (16 * (A + 1) + 1) * (m : ℝ) ^ ε := by ring
  have hbase : 0 ≤ 1 + Real.log (m : ℝ) := by
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    linarith
  have hsumA : (1 + Real.log (m : ℝ)) ^ A ≤ ((16 * (A + 1) + 1) * (m : ℝ) ^ ε) ^ A :=
    Real.rpow_le_rpow hbase hsum hA
  have hsplit : ((16 * (A + 1) + 1) * (m : ℝ) ^ ε) ^ A =
      (16 * (A + 1) + 1) ^ A * ((m : ℝ) ^ ε) ^ A := by
    exact Real.mul_rpow (by nlinarith) (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le m)) ε)
  have hpowA : ((m : ℝ) ^ ε) ^ A = (m : ℝ) ^ (ε * A) := by
    rw [← Real.rpow_mul (by exact_mod_cast (Nat.zero_le m)) ε A]
  have hmεA : (m : ℝ) ^ (ε * A) ≤ (m : ℝ) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm1 hAε
  calc
    (1 + Real.log (m : ℝ)) ^ A ≤ ((16 * (A + 1) + 1) * (m : ℝ) ^ ε) ^ A := hsumA
    _ = (16 * (A + 1) + 1) ^ A * ((m : ℝ) ^ ε) ^ A := hsplit
    _ = C * (m : ℝ) ^ (ε * A) := by
      rw [hpowA]
    _ ≤ C * (m : ℝ) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hmεA hCpos

/-! ### Smooth sums and twist orbits -/

/-- For a finite set `S` and `A ≥ 0`,
`∑_{b ≥ 1, p ∣ b ⇒ p ∈ S} d₂(b) (1 + log b)^A b^{-1/2} < ∞`.
Write `b = ∏_{p ∈ S} p^{j_p}`; the divisor count satisfies `d₂(b) = ∏ (j_p + 1)`, a polynomial in
`1 + ∑ j_p log p` is bounded by a fixed product of powers of `1 + j_p`, and each one-variable
series is a polynomial times the geometric sequence `p^{-j_p/2}`, hence converges. -/
theorem summable_divisorFunction_smooth (S : Finset ℕ) {A : ℝ} (hA : 0 ≤ A) :
    Summable (fun b : {b : ℕ // 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S} =>
      (divisorFunction 2 b.1 : ℝ) * (1 + Real.log (b.1 : ℝ)) ^ A * (b.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  let P : ℕ → Prop := fun b => 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S
  let N : ℕ := S.sup id + 1
  let G : ℕ → ℝ := fun m => (divisorFunction 2 m : ℝ) * (m : ℝ) ^ (-(7 / 16 : ℝ))
  have hDN : ∀ b : ℕ, P b → b ∈ N.smoothNumbers := by
    intro b hb
    rw [Nat.mem_smoothNumbers_iff_primeFactors_subset]
    constructor
    · exact ne_of_gt hb.1
    · intro p hp
      rw [Nat.mem_primesBelow]
      constructor
      · have hpS : p ∈ S := hb.2 p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
        have hle : p ≤ S.sup id := Finset.le_sup (f := id) hpS
        change p < S.sup id + 1
        omega
      · exact (Nat.mem_primeFactors.mp hp).1
  have hGnn : ∀ m : ℕ, 0 ≤ G m := by
    intro m
    dsimp [G]
    exact mul_nonneg (by exact_mod_cast (Nat.zero_le (divisorFunction 2 m)))
      (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le m)) _)
  have hf1 : G 1 = 1 := by
    dsimp [G]
    rw [divisorFunction_two_eq_card_divisors 1 (by norm_num)]
    norm_num
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → G (m * n) = G m * G n := by
    intro m n hcop
    dsimp [G]
    by_cases hm0 : m = 0
    · subst m
      simp [Real.zero_rpow]
    · by_cases hn0 : n = 0
      · subst n
        simp [Real.zero_rpow]
      · rw [divisorFunction_two_eq_card_divisors (m * n) (mul_ne_zero hm0 hn0)]
        rw [divisorFunction_two_eq_card_divisors m hm0]
        rw [divisorFunction_two_eq_card_divisors n hn0]
        rw [Nat.Coprime.card_divisors_mul hcop]
        rw [Nat.cast_mul, Nat.cast_mul]
        rw [Real.mul_rpow (by exact_mod_cast (Nat.zero_le m)) (by exact_mod_cast (Nat.zero_le n))]
        ring
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖G (p ^ n)‖) := by
    intro p hp
    let r : ℝ := (p : ℝ) ^ (-(7 / 16 : ℝ))
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp
    have hppos : 0 < (p : ℝ) := by exact_mod_cast (Nat.Prime.pos hp)
    have hrnonneg : 0 ≤ r := by
      dsimp [r]
      exact Real.rpow_nonneg (le_of_lt hppos) _
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hrnonneg]
      dsimp [r]
      rw [Real.rpow_neg (le_of_lt hppos)]
      exact inv_lt_one_of_one_lt₀
        (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) (by norm_num))
    have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
      simpa [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := r) hr)
    have hs2 : Summable (fun n : ℕ => r ^ n) :=
      summable_geometric_of_lt_one hrnonneg
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hrnonneg] using hr)
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
      have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) =
          fun n : ℕ => (n : ℝ) * r ^ n + r ^ n := by
        funext n
        norm_num
        ring
      rw [hfun]
      exact hs1.add hs2
    have hterm : ∀ n : ℕ, ‖G (p ^ n)‖ = ((n + 1 : ℕ) : ℝ) * r ^ n := by
      intro n
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnn (p ^ n))]
      dsimp [G, r]
      rw [divisorFunction_two_prime_pow p hp n]
      have hpow : ((p ^ n : ℕ) : ℝ) ^ (-(7 / 16 : ℝ)) = ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ n := by
        calc
          ((p ^ n : ℕ) : ℝ) ^ (-(7 / 16 : ℝ)) = ((p : ℝ) ^ n) ^ (-(7 / 16 : ℝ)) := by
            rw [Nat.cast_pow]
          _ = ((p : ℝ) ^ (n : ℝ)) ^ (-(7 / 16 : ℝ)) := by
            rw [← Real.rpow_natCast]
          _ = (p : ℝ) ^ ((n : ℝ) * (-(7 / 16 : ℝ))) := by
            rw [Real.rpow_mul (le_of_lt hppos)]
          _ = (p : ℝ) ^ ((-(7 / 16 : ℝ)) * (n : ℝ)) := by
            congr 1
            ring
          _ = ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ (n : ℝ) := by
            rw [Real.rpow_mul (le_of_lt hppos)]
          _ = ((p : ℝ) ^ (-(7 / 16 : ℝ))) ^ n := by
            rw [Real.rpow_natCast]
      rw [hpow]
    simpa [hterm] using hs
  have hG : Summable (fun m : N.smoothNumbers => ‖G m.1‖) := by
    exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (R := ℝ) (f := G)
      hf1 hmul hsum N).1
  have hG' : Summable (fun m : N.smoothNumbers => G m.1) := by
    have hGabs : (fun m : N.smoothNumbers => ‖G m.1‖) = fun m : N.smoothNumbers => G m.1 := by
      funext m
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnn m.1)]
    exact hGabs ▸ hG
  have hGD : Summable (fun b : {b : ℕ // P b} => G b.1) := by
    refine summable_of_sum_le (c := ∑' m : N.smoothNumbers, G m.1) ?_ ?_
    · intro b
      exact hGnn b.1
    · intro u
      let v : Finset N.smoothNumbers :=
        u.image (fun b : {b : ℕ // P b} => (⟨b.1, hDN b.1 b.2⟩ : N.smoothNumbers))
      have hsum_eq : (∑ m ∈ v, G m.1) = ∑ b ∈ u, G b.1 := by
        rw [Finset.sum_image]
        intro b hb c hc hbc
        apply Subtype.ext
        simpa using congrArg Subtype.val hbc
      have hle : (∑ m ∈ v, G m.1) ≤ ∑' m : N.smoothNumbers, G m.1 := by
        exact Summable.sum_le_tsum v (fun m _ => hGnn m.1) hG'
      calc
        (∑ b ∈ u, G b.1) = ∑ m ∈ v, G m.1 := hsum_eq.symm
        _ ≤ ∑' m : N.smoothNumbers, G m.1 := hle
  rcases log_pow_bound A hA with ⟨C, hC0, hClog⟩
  have hnn : ∀ b : {b : ℕ // P b},
      0 ≤ (divisorFunction 2 b.1 : ℝ) * (1 + Real.log (b.1 : ℝ)) ^ A *
        (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro b
    have hb1 : 1 ≤ (b.1 : ℝ) := by exact_mod_cast b.2.1
    have hlog : 0 ≤ 1 + Real.log (b.1 : ℝ) := by
      have : 0 ≤ Real.log (b.1 : ℝ) := Real.log_nonneg hb1
      linarith
    have h1 : 0 ≤ (divisorFunction 2 b.1 : ℝ) := by exact_mod_cast (Nat.zero_le _)
    have h2 : 0 ≤ (1 + Real.log (b.1 : ℝ)) ^ A := Real.rpow_nonneg hlog A
    have h3 : 0 ≤ (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le b.1)) _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hle : ∀ b : {b : ℕ // P b},
      (divisorFunction 2 b.1 : ℝ) * (1 + Real.log (b.1 : ℝ)) ^ A * (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        C * G b.1 := by
    intro b
    have hb1 : 1 ≤ (b.1 : ℝ) := by exact_mod_cast b.2.1
    have hlog := hClog b.1 (by exact_mod_cast b.2.1)
    have hnonneg : 0 ≤ (divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      exact mul_nonneg (by exact_mod_cast (Nat.zero_le _))
        (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le b.1)) _)
    calc
      (divisorFunction 2 b.1 : ℝ) * (1 + Real.log (b.1 : ℝ)) ^ A * (b.1 : ℝ) ^ (-(1 / 2 : ℝ))
          = (divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              (1 + Real.log (b.1 : ℝ)) ^ A := by
            ring
      _ ≤ (divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C * (b.1 : ℝ) ^ (1 / 16 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hlog hnonneg
      _ = C * ((divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(7 / 16 : ℝ))) := by
            have hpow : (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (b.1 : ℝ) ^ (1 / 16 : ℝ) =
                (b.1 : ℝ) ^ (-(7 / 16 : ℝ)) := by
              rw [← Real.rpow_add (by exact_mod_cast b.2.1)]
              congr 1
              norm_num
            calc
              (divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (C * (b.1 : ℝ) ^ (1 / 16 : ℝ))
                  = C * ((divisorFunction 2 b.1 : ℝ) *
                      ((b.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (b.1 : ℝ) ^ (1 / 16 : ℝ))) := by
                    ring
              _ = C * ((divisorFunction 2 b.1 : ℝ) * (b.1 : ℝ) ^ (-(7 / 16 : ℝ))) := by
                    rw [hpow]
  have hCsum : Summable (fun b : {b : ℕ // P b} => C * G b.1) := Summable.mul_left C hGD
  exact Summable.of_nonneg_of_le hnn hle hCsum

end AnalyticRankExpDecay
