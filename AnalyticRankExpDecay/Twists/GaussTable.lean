module

public import AnalyticRankExpDecay.SecondMoment.Defs

import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

import AnalyticRankExpDecay.NumberTheory.Quadratic.GaussSums

/-!
# The Gauss sum prime-power table

We compute (Soundararajan, Lemma 2.3) the values of
`G_k(p^b) = a_{p^b} τ_k(p^b)` at odd prime powers.

* For even `b ≥ 1`, `(j / p^b) = 𝟙_{p ∤ j}` and `a_{p^b} = 1`, so `G_k(p^b)` is the Ramanujan sum
  `∑_{j < p^b} e(jk/p^b) - ∑_{s < p^{b-1}} e(sk/p^{b-1})`.
* For odd `b = c + 1`, `(j / p^b) = (j / p)` and `a_{p^b} = a_p`; splitting `j = p s + r` gives
  `τ_k(p^{c+1}) = 𝟙_{p^c ∣ k} p^c τ_{k/p^c}(p)`, and `τ_{k'}(p) = (k'/p) τ_1(p)`.
* The classical evaluation `a_p τ_1(p) = √p` follows from Gauss's evaluation of
  `∑_{r < p} e(r²/p)` (TauCeti's `sum_range_cexp_two_pi_I_sq_div`) and the count
  `#{x : x² = a} = 1 + (a/p)` (Mathlib's `quadraticChar_card_sqrts`).

## Main results

* `quadraticGauss_prime_pow_eq`, `quadraticGauss_zero_prime_pow`: the table of `G_k(p^b)`.

## References

* K. Soundararajan, *Nonvanishing of quadratic Dirichlet L-functions at s = 1/2*, Ann. of Math. (2)
  152 (2000), 447–488, Lemma 2.3, p. 456.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

/-! ### The statement -/

open scoped BigOperators

open AnalyticRankExpDecay

/-- `∑_{j<N} e(jk/N) = N·𝟙_{N ∣ k}`. -/
private theorem sum_range_exp_mul (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∑ j ∈ Finset.range N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) with hζ
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      exact ⟨c, by push_cast; field_simp⟩
    simp [this]
  · have hζN : ζ ^ N = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨k, by field_simp⟩
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply h
      refine ⟨n, ?_⟩
      have hk : (k : ℂ) = (N : ℂ) * (n : ℂ) := by
        have h2 : (k : ℂ) = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) * (N : ℂ) /
            (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp
        rw [h2, hn]
        field_simp
      exact_mod_cast hk
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

/-- Splitting `j < p M` as `j = p s + r` with `s < M`, `r < p`. -/
private theorem sum_range_mul_split (p M : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range (p * M), f j =
      ∑ s ∈ Finset.range M, ∑ r ∈ Finset.range p, f (p * s + r) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- A sum over the residues `0, …, p-1` of a function on `ZMod p` is the sum over `ZMod p`. -/
private theorem sum_range_zmod {m : ℕ} [NeZero m] (Ψ : ZMod m → ℂ) :
    ∑ b ∈ Finset.range m, Ψ (b : ZMod m) = ∑ x : ZMod m, Ψ x := by
  refine Finset.sum_nbij' (fun b => (b : ZMod m)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro b hb
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
  · intro x _
    simp
  · intro b _
    rfl

section Prime

variable (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2)

include hp2

private theorem odd_prime : Odd p := hpF.out.odd_of_ne_two hp2

private theorem quadraticCharacter_natCast_prime (j : ℤ) :
    quadraticCharacter j (p : ℤ) = ((legendreSym p j : ℤ) : ℂ) := by
  rw [quadraticCharacter_natCast_eq_jacobiSym j (odd_prime p hp2),
    jacobiSym.legendreSym.to_jacobiSym]

private theorem quadraticCharacter_natCast_prime_pow (j : ℤ) (b : ℕ) :
    quadraticCharacter j ((p ^ b : ℕ) : ℤ) = quadraticCharacter j (p : ℤ) ^ b := by
  have hodd := odd_prime p hp2
  rw [quadraticCharacter_natCast_eq_jacobiSym j hodd.pow, jacobiSym.pow_right, Int.cast_pow,
    quadraticCharacter_natCast_eq_jacobiSym j hodd]

private theorem quadraticCharacter_natCast_prime_sq (j : ℤ) (hj : ¬ (p : ℤ) ∣ j) :
    quadraticCharacter j (p : ℤ) ^ 2 = 1 := by
  rw [quadraticCharacter_natCast_prime p hp2, ← Int.cast_pow, legendreSym.sq_one p ?_, Int.cast_one]
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem quadraticCharacter_natCast_prime_dvd (j : ℤ) (hj : (p : ℤ) ∣ j) :
    quadraticCharacter j (p : ℤ) = 0 := by
  rw [quadraticCharacter_natCast_prime p hp2, (legendreSym.eq_zero_iff p j).mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd j p).mpr hj), Int.cast_zero]

private theorem quadraticCharacter_natCast_prime_pow_even (b : ℕ) (hb : Even b) (hb1 : 1 ≤ b)
    (j : ℤ) :
    quadraticCharacter j ((p ^ b : ℕ) : ℤ) = if (p : ℤ) ∣ j then 0 else 1 := by
  rw [quadraticCharacter_natCast_prime_pow p hp2]
  obtain ⟨c, rfl⟩ := hb
  split_ifs with h
  · rw [quadraticCharacter_natCast_prime_dvd p hp2 j h, zero_pow (by omega)]
  · rw [← two_mul, pow_mul, quadraticCharacter_natCast_prime_sq p hp2 j h, one_pow]

private theorem quadraticCharacter_natCast_prime_pow_odd (b : ℕ) (hb : Odd b) (j : ℤ) :
    quadraticCharacter j ((p ^ b : ℕ) : ℤ) = quadraticCharacter j (p : ℤ) := by
  rw [quadraticCharacter_natCast_prime_pow p hp2]
  obtain ⟨c, rfl⟩ := hb
  by_cases h : (p : ℤ) ∣ j
  · rw [quadraticCharacter_natCast_prime_dvd p hp2 j h, zero_pow (by omega)]
  · rw [pow_succ, pow_mul, quadraticCharacter_natCast_prime_sq p hp2 j h, one_pow, one_mul]

omit hp2 in
private theorem not_dvd_neg_one : ¬ (p : ℤ) ∣ -1 := by
  rw [Int.dvd_neg]
  intro h
  have h1 := Int.le_of_dvd one_pos h
  have h2 := hpF.out.two_le
  omega

private theorem normalizer_even (b : ℕ) (hb : Even b) (hb1 : 1 ≤ b) :
    gaussNormalizer (p ^ b) = 1 := by
  unfold gaussNormalizer
  rw [quadraticCharacter_natCast_prime_pow_even p hp2 b hb hb1, ite_eq_right (not_dvd_neg_one p)]
  ring

private theorem normalizer_odd (b : ℕ) (hb : Odd b) :
    gaussNormalizer (p ^ b) = gaussNormalizer p := by
  unfold gaussNormalizer
  rw [quadraticCharacter_natCast_prime_pow_odd p hp2 b hb]

/-- For even `c + 1`, `τ_k(p^{c+1})` is the Ramanujan sum
`p^{c+1} 𝟙_{p^{c+1} ∣ k} - p^c 𝟙_{p^c ∣ k}`. -/
private theorem tau_even (c : ℕ) (hc : Even (c + 1)) (k : ℤ) :
    quadraticGaussTau k (p ^ (c + 1)) =
      (if (p : ℤ) ^ (c + 1) ∣ k then (p : ℂ) ^ (c + 1) else 0) -
        (if (p : ℤ) ^ c ∣ k then (p : ℂ) ^ c else 0) := by
  have hp0 : 0 < p := hpF.out.pos
  set E : ℕ → ℂ := fun j => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) /
      ((p ^ (c + 1) : ℕ) : ℂ)) with hE
  have h1 : quadraticGaussTau k (p ^ (c + 1)) =
      ∑ j ∈ Finset.range (p ^ (c + 1)), E j - ∑ j ∈ Finset.range (p ^ (c + 1)),
        (if (p : ℤ) ∣ (j : ℤ) then E j else 0) := by
    unfold quadraticGaussTau
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quadraticCharacter_natCast_prime_pow_even p hp2 (c + 1) hc (by omega)]
    split_ifs <;> simp [hE]
  have h2 : ∑ j ∈ Finset.range (p ^ (c + 1)), E j =
      if (p : ℤ) ^ (c + 1) ∣ k then (p : ℂ) ^ (c + 1) else 0 := by
    rw [hE, sum_range_exp_mul _ (pow_pos hp0 _) k]
    push_cast
    rfl
  have h3 : ∑ j ∈ Finset.range (p ^ (c + 1)), (if (p : ℤ) ∣ (j : ℤ) then E j else 0) =
      if (p : ℤ) ^ c ∣ k then (p : ℂ) ^ c else 0 := by
    have hr : Finset.range (p ^ (c + 1)) = Finset.range (p * p ^ c) := by rw [pow_succ']
    rw [hr, sum_range_mul_split]
    have hin : ∀ s : ℕ, ∑ r ∈ Finset.range p,
        (if (p : ℤ) ∣ ((p * s + r : ℕ) : ℤ) then E (p * s + r) else 0) = E (p * s) := by
      intro s
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r hr hr0
        rw [ite_eq_right]
        intro hd
        have hd' : p ∣ p * s + r := Int.natCast_dvd_natCast.mp hd
        have : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p s)).mp hd'
        exact hr0 (Nat.eq_zero_of_dvd_of_lt this (Finset.mem_range.mp hr))
      · intro h
        exact absurd (Finset.mem_range.mpr hp0) h
    have hE' : ∀ s : ℕ, E (p * s) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
        (k : ℂ) / ((p ^ c : ℕ) : ℂ)) := by
      intro s
      simp only [hE]
      have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      congr 1
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl fun s _ => hin s, Finset.sum_congr rfl fun s _ => hE' s,
      sum_range_exp_mul _ (pow_pos hp0 _) k]
    push_cast
    rfl
  rw [h1, h2, h3]

/-- For odd `c + 1`, `τ_k(p^{c+1}) = 𝟙_{p^c ∣ k} p^c τ_{k/p^c}(p)`. -/
private theorem tau_odd (c : ℕ) (hc : Odd (c + 1)) (k : ℤ) :
    quadraticGaussTau k (p ^ (c + 1)) =
      if (p : ℤ) ^ c ∣ k then (p : ℂ) ^ c * quadraticGaussTau (k / (p : ℤ) ^ c) p else 0 := by
  have hp0 : 0 < p := hpF.out.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hodd := odd_prime p hp2
  set A : ℕ → ℂ := fun r => quadraticCharacter (r : ℤ) (p : ℤ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (k : ℂ) / ((p ^ (c + 1) : ℕ) : ℂ))
    with hA
  set B : ℕ → ℂ := fun s =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (k : ℂ) / ((p ^ c : ℕ) : ℂ)) with hB
  have h0 : quadraticGaussTau k (p ^ (c + 1)) = ∑ j ∈ Finset.range (p ^ (c + 1)), A j := by
    unfold quadraticGaussTau
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hA]
    rw [quadraticCharacter_natCast_prime_pow_odd p hp2 (c + 1) hc]
  have hsplit : ∀ s r : ℕ, A (p * s + r) = A r * B s := by
    intro s r
    have hmod : ((p * s + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD p] :=
      (Int.modEq_iff_dvd).mpr ⟨-(s : ℤ), by push_cast; ring⟩
    simp only [hA, hB]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((p * s + r : ℕ) : ℂ) * (k : ℂ) /
        ((p ^ (c + 1) : ℕ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (k : ℂ) / ((p ^ (c + 1) : ℕ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (k : ℂ) / ((p ^ c : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [quadraticCharacter_natCast_modEq hodd hmod, harg, Complex.exp_add]
    ring
  have h1 : quadraticGaussTau k (p ^ (c + 1)) =
      (∑ r ∈ Finset.range p, A r) * ∑ s ∈ Finset.range (p ^ c), B s := by
    have hr : Finset.range (p ^ (c + 1)) = Finset.range (p * p ^ c) := by rw [pow_succ']
    rw [h0, hr, sum_range_mul_split, Finset.sum_mul_sum]
    simp only [hsplit]
    exact Finset.sum_comm
  have h2 : ∑ s ∈ Finset.range (p ^ c), B s =
      if (p : ℤ) ^ c ∣ k then (p : ℂ) ^ c else 0 := by
    rw [hB, sum_range_exp_mul _ (pow_pos hp0 _) k]
    push_cast
    rfl
  rw [h1, h2]
  split_ifs with h
  · obtain ⟨k', rfl⟩ := h
    have hpc : (p : ℤ) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp0.ne')
    rw [Int.mul_ediv_cancel_left _ hpc, mul_comm]
    congr 1
    unfold quadraticGaussTau
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hA]
    congr 2
    push_cast
    field_simp
    ring
  · rw [mul_zero]

/-- `τ_k(p) = (k/p) τ_1(p)`. -/
private theorem tau_scale (k : ℤ) :
    quadraticGaussTau k p = quadraticCharacter k (p : ℤ) * quadraticGaussTau 1 p := by
  have hodd := odd_prime p hp2
  by_cases hk : (p : ℤ) ∣ k
  · rw [quadraticCharacter_natCast_prime_dvd p hp2 k hk, zero_mul]
    obtain ⟨t, rfl⟩ := hk
    have h0 : quadraticGaussTau ((p : ℤ) * t) p = quadraticGaussTau 0 p := by
      unfold quadraticGaussTau
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpF.out.ne_zero
      have : 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (((p : ℤ) * t : ℤ) : ℂ) / (p : ℂ) =
          ((b * t : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [h0, quadraticGaussTau_zero_eq hodd, ite_eq_right (Irreducible.not_isSquare hpF.out)]
  · have : NeZero p := ⟨hpF.out.ne_zero⟩
    have hu : IsUnit ((k : ℤ) : ZMod p) := by
      rw [isUnit_iff_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hk
    have key := sum_range_periodic_affine (gaussTauTerm 1 p) (gaussTauTerm_periodic 1 hodd) k 0 hu
    rw [← quadraticGaussTau_eq_sum_gaussTauTerm] at key
    have hterm : ∀ b : ℕ, gaussTauTerm 1 p (k * b + 0) =
        quadraticCharacter k (p : ℤ) * gaussTauTerm k p b := by
      intro b
      unfold gaussTauTerm
      rw [add_zero, quadraticCharacter_natCast_mul_left k b hodd,
        mul_assoc (quadraticCharacter k (p : ℤ))]
      congr 3
      push_cast
      ring
    simp only [hterm, ← Finset.mul_sum, ← quadraticGaussTau_eq_sum_gaussTauTerm] at key
    rw [← key, ← mul_assoc, ← pow_two, quadraticCharacter_natCast_prime_sq p hp2 k hk, one_mul]

/-- The classical evaluation `a_p τ_1(p) = √p` (Gauss). -/
private theorem normalizer_mul_tau_one :
    gaussNormalizer p * quadraticGaussTau 1 p = ((Real.sqrt p : ℝ) : ℂ) := by
  have : NeZero p := ⟨hpF.out.ne_zero⟩
  have hp0 : 0 < p := hpF.out.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ψ : ZMod p → ℂ := fun x =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ)) with hψdef
  have hψ : ∀ n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ)) =
      ψ (n : ZMod p) := by
    intro n
    simp only [hψdef, ZMod.val_natCast]
    have hn : (n : ℂ) = ((n % p : ℕ) : ℂ) + ((n / p : ℕ) : ℂ) * p := by
      exact_mod_cast (by rw [mul_comm]; exact (Nat.mod_add_div n p).symm :
        n = n % p + n / p * p)
    have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((n % p : ℕ) : ℂ) / (p : ℂ) +
          ((n / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hn]
      field_simp
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  -- `τ_1(p) = ∑_x χ(x) ψ(x)`
  have hL : quadraticGaussTau 1 p =
      ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * ψ x := by
    unfold quadraticGaussTau
    rw [← sum_range_zmod]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [quadraticCharacter_natCast_prime p hp2, Int.cast_one, mul_one, hψ r]
    congr 2
    simp [legendreSym]
  -- `∑_{r<p} e(r²/p) = ∑_x ψ(x²)`
  have hR : ∑ r ∈ Finset.range p,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (p : ℂ)) =
      ∑ x : ZMod p, ψ (x ^ 2) := by
    rw [← sum_range_zmod]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Nat.cast_pow, hψ, Nat.cast_pow]
  -- `∑_x ψ(x²) = ∑_a (χ(a) + 1) ψ(a)`
  have hfib : ∑ x : ZMod p, ψ (x ^ 2) =
      ∑ a : ZMod p, (((quadraticChar (ZMod p) a : ℤ) : ℂ) + 1) * ψ a := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2) (fun x => ψ (x ^ 2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ x ∈ Finset.univ with x ^ 2 = a, ψ (x ^ 2) =
        ∑ x ∈ Finset.univ with x ^ 2 = a, ψ a :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    have hset : (Finset.univ.filter fun x : ZMod p => x ^ 2 = a) =
        {x : ZMod p | x ^ 2 = a}.toFinset := by
      ext x
      simp
    have hc := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts hchar a)
    push_cast at hc
    rw [h1, Finset.sum_const, nsmul_eq_mul, hset, hc]
  have hψsum : ∑ a : ZMod p, ψ a = 0 := by
    rw [← sum_range_zmod]
    have h := sum_range_exp_mul p hp0 1
    have hnd : ¬ (p : ℤ) ∣ 1 := fun h' =>
      hpF.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h')
    rw [ite_eq_right hnd] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hψ r, Int.cast_one, mul_one]
  have htau : quadraticGaussTau 1 p =
      (1 + Complex.I) / 2 * (1 + (-Complex.I) ^ p) * ((Real.sqrt p : ℝ) : ℂ) := by
    rw [← TauCeti.sum_range_cexp_two_pi_I_sq_div p, hR, hfib, hL]
    simp only [add_mul, one_mul, Finset.sum_add_distrib, hψsum, add_zero]
  rw [htau]
  unfold gaussNormalizer
  rw [quadraticCharacter_natCast_prime p hp2, legendreSym.at_neg_one hp2]
  have hodd := odd_prime p hp2
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hodd with ⟨t, ht⟩
    omega
  have hIp : (-Complex.I) ^ p = (-Complex.I) ^ (p % 4) := by
    conv_lhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul]
    rw [show (-Complex.I) ^ 4 = 1 by rw [neg_pow, Complex.I_pow_four]; norm_num, one_pow,
      one_mul]
  rw [hIp]
  set s : ℂ := ((Real.sqrt p : ℝ) : ℂ)
  rcases h4 with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, h]
    push_cast
    linear_combination (-(1 / 2) * s) * Complex.I_sq
  · rw [ZMod.χ₄_nat_three_mod_four h, h]
    push_cast
    linear_combination (s * (Complex.I ^ 3 + Complex.I ^ 2 - Complex.I - 2) / 2) * Complex.I_sq

/-- `G_k(p^{c+1}) = p^{c+1} 𝟙_{p^{c+1} ∣ k} - p^c 𝟙_{p^c ∣ k}` for even `c + 1`. -/
private theorem gauss_even (c : ℕ) (hc : Even (c + 1)) (k : ℤ) :
    quadraticGauss k (p ^ (c + 1)) =
      (if (p : ℤ) ^ (c + 1) ∣ k then (p : ℂ) ^ (c + 1) else 0) -
        (if (p : ℤ) ^ c ∣ k then (p : ℂ) ^ c else 0) := by
  unfold quadraticGauss
  rw [normalizer_even p hp2 (c + 1) hc (by omega), one_mul, tau_even p hp2 c hc k]

/-- `G_k(p^{c+1}) = 𝟙_{p^c ∣ k} (k p^{-c} / p) p^c √p` for odd `c + 1`. -/
private theorem gauss_odd (c : ℕ) (hc : Odd (c + 1)) (k : ℤ) :
    quadraticGauss k (p ^ (c + 1)) =
      if (p : ℤ) ^ c ∣ k then
        quadraticCharacter (k / (p : ℤ) ^ c) (p : ℤ) * (p : ℂ) ^ c * ((Real.sqrt p : ℝ) : ℂ)
      else 0 := by
  unfold quadraticGauss
  rw [normalizer_odd p hp2 (c + 1) hc, tau_odd p hp2 c hc k]
  split_ifs
  · rw [tau_scale p hp2 (k / (p : ℤ) ^ c), ← normalizer_mul_tau_one p hp2]
    ring
  · rw [mul_zero]

end Prime

/-- **The Gauss sum at an odd prime power** (Soundararajan, Lemma 2.3,
p. 456; Li, Lemma 2.2): for an odd prime `p`, `p^a ∥ k ≠ 0` and `b ≥ 1`, `G_k(p^b)` is `0` for odd
`b ≤ a`, `φ(p^b)` for even `b ≤ a`, `-p^a` for even `b = a + 1`, `(k p^{-a} / p) p^a √p` for odd
`b = a + 1`, and `0` for `b ≥ a + 2`. -/
theorem quadraticGauss_prime_pow_eq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℤ) (b : ℕ)
    (hb : 1 ≤ b) (a : ℕ) (ha : (p : ℤ) ^ a ∣ k) (ha1 : ¬ (p : ℤ) ^ (a + 1) ∣ k) :
    quadraticGauss k (p ^ b) =
      if b ≤ a then
        (if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0)
      else if b = a + 1 then
        (if Even b then -((p : ℂ) ^ a)
          else quadraticCharacter (k / (p : ℤ) ^ a) (p : ℤ) * (p : ℂ) ^ a *
            ((Real.sqrt p : ℝ) : ℂ))
      else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have htot : ((Nat.totient (p ^ (c + 1)) : ℕ) : ℂ) = (p : ℂ) ^ (c + 1) - (p : ℂ) ^ c := by
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le]
    push_cast
    ring
  have hdvd_iff : ∀ a n : ℕ, (p : ℤ) ^ a ∣ k → ¬ (p : ℤ) ^ (a + 1) ∣ k →
      ((p : ℤ) ^ n ∣ k ↔ n ≤ a) := by
    intro a n ha ha1
    constructor
    · intro hn
      by_contra hlt
      exact ha1 ((pow_dvd_pow (p : ℤ) (by omega)).trans hn)
    · intro hle
      exact (pow_dvd_pow (p : ℤ) hle).trans ha
  rcases Nat.even_or_odd (c + 1) with he | ho
  · rw [gauss_even p hp2 c he k]
    simp only [hdvd_iff a (c + 1) ha ha1, hdvd_iff a c ha ha1, he, ↓reduceIte]
    by_cases h1 : c + 1 ≤ a
    · rw [ite_eq_left h1, ite_eq_left (by omega : c ≤ a), ite_eq_left h1, htot]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : c = a
      · subst h2
        rw [ite_eq_left le_rfl, ite_eq_left rfl]
        ring
      · rw [ite_eq_right (show ¬ c ≤ a by omega), ite_eq_right (show ¬ c + 1 = a + 1 by omega)]
        ring
  · have hne : ¬ Even (c + 1) := Nat.not_even_iff_odd.mpr ho
    rw [gauss_odd p hp2 c ho k]
    simp only [hdvd_iff a c ha ha1, hne, ↓reduceIte]
    by_cases h1 : c + 1 ≤ a
    · rw [ite_eq_left (by omega : c ≤ a), ite_eq_left h1]
      have hpk : (p : ℤ) ^ c * (p : ℤ) ∣ k := by
        rw [← pow_succ]
        exact (hdvd_iff a (c + 1) ha ha1).mpr h1
      rw [quadraticCharacter_natCast_prime_dvd p hp2 _ (Int.dvd_div_of_mul_dvd hpk), zero_mul,
        zero_mul]
    · rw [ite_eq_right h1]
      by_cases h2 : c = a
      · subst h2
        rw [ite_eq_left le_rfl, ite_eq_left rfl]
      · rw [ite_eq_right (show ¬ c ≤ a by omega), ite_eq_right (show ¬ c + 1 = a + 1 by omega)]

/-- **The Gauss sum `G_0` at an odd prime power**:
`G_0(p^b) = φ(p^b)` for even `b ≥ 1` and `0` for odd `b`. -/
theorem quadraticGauss_zero_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (b : ℕ) (hb : 1 ≤ b) :
    quadraticGauss 0 (p ^ b) = if Even b then ((Nat.totient (p ^ b) : ℕ) : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have htot : ((Nat.totient (p ^ (c + 1)) : ℕ) : ℂ) = (p : ℂ) ^ (c + 1) - (p : ℂ) ^ c := by
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le]
    push_cast
    ring
  have hdvd_iff : ∀ a n : ℕ, (p : ℤ) ^ a ∣ 0 → ¬ (p : ℤ) ^ (a + 1) ∣ 0 →
      ((p : ℤ) ^ n ∣ 0 ↔ n ≤ a) := by
    intro a n ha ha1
    constructor
    · intro hn
      by_contra hlt
      exact ha1 ((pow_dvd_pow (p : ℤ) (by omega)).trans hn)
    · intro hle
      exact (pow_dvd_pow (p : ℤ) hle).trans ha
  rcases Nat.even_or_odd (c + 1) with he | ho
  · rw [gauss_even p hp2 c he 0, ite_eq_left (dvd_zero _), ite_eq_left (dvd_zero _),
      ite_eq_left he, htot]
  · have hne : ¬ Even (c + 1) := Nat.not_even_iff_odd.mpr ho
    rw [gauss_odd p hp2 c ho 0, ite_eq_left (dvd_zero _), ite_eq_right hne, Int.zero_ediv,
      quadraticCharacter_natCast_prime_dvd p hp2 0 (dvd_zero _), zero_mul, zero_mul]

end AnalyticRankExpDecay
