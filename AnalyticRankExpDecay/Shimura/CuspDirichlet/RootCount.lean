module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.TypeStar

/-!
# Square roots modulo `d`, and the arithmetic functions `ρ_m` and `β_m = μ * ρ_m`

`rootCountFn m d = #{0 ≤ y < d : d ∣ m - y²}` counts the square roots of `m` modulo `d`; as an
arithmetic function (`rootCountArith m`) it is multiplicative by the Chinese remainder theorem,
hence so is `beta m = μ * rootCountArith m`. The Fourier coefficients of the Eisenstein series at
`∞` are Dirichlet series in `β_m`. The file also has the finite exponential sums used to compute
them.

## Main results

* `rootCountArith_isMultiplicative`, `beta_isMultiplicative`: `ρ_m` and `β_m` are multiplicative.
* `sum_range_mul`: `∑_{y < k d} f y = ∑_{q < k} ∑_{r < d} f (q d + r)`.
* `card_filter_dvd_sub_sq`: for `d ∣ c`, `#{y < c : d ∣ m - y²} = (c/d) ρ_m(d)`.
* `sum_exp_orthogonality`: `∑_{j < L} e(jB/L) = L [L ∣ B]`.
* `sum_coprime_exp`: `∑_{r < M, (r, c) = 1} e(rB/M) = ∑_{e ∣ c} μ(e) (M/e) [(M/e) ∣ B]` for
  `c ∣ M`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped ArithmeticFunction.Moebius

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- `ρ_m(d) = #{0 ≤ y < d : d ∣ m - y²}`. -/
def rootCountFn (m : ℤ) (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun y : ℕ => (d : ℤ) ∣ m - (y : ℤ) ^ 2)).card

/-- `ρ_m` as an arithmetic function. -/
def rootCountArith (m : ℤ) : ArithmeticFunction ℤ :=
    ⟨fun d => (rootCountFn m d : ℤ), by simp [rootCountFn]⟩

theorem rootCountArith_apply (m : ℤ) (d : ℕ) : rootCountArith m d = (rootCountFn m d : ℤ) := rfl

/-- `β_m = μ * ρ_m`. -/
def beta (m : ℤ) : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ) * rootCountArith m

/-! ### Finite sums over ranges -/

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k d : ℕ) :
    ∑ y ∈ range (k * d), f y = ∑ q ∈ range k, ∑ r ∈ range d, f (q * d + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The count `#{y < c : d ∣ m - y²} = (c/d) ρ_m(d)` for `d ∣ c`. -/
theorem card_filter_dvd_sub_sq (m : ℤ) {c d : ℕ} (hd : d ∣ c) :
    ((range c).filter (fun y : ℕ => (d : ℤ) ∣ m - (y : ℤ) ^ 2)).card =
      c / d * rootCountFn m d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · obtain rfl : c = 0 := Nat.eq_zero_of_zero_dvd hd
    simp [rootCountFn]
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hd0, mul_comm d k, rootCountFn, Finset.card_filter,
    Finset.card_filter, sum_range_mul]
  have hin : ∀ q : ℕ, (∑ r ∈ range d, if (d : ℤ) ∣ m - (((q * d + r : ℕ) : ℤ)) ^ 2 then 1 else 0) =
      ∑ r ∈ range d, if (d : ℤ) ∣ m - (r : ℤ) ^ 2 then 1 else 0 := by
    intro q
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h : (d : ℤ) ∣ ((q * d + r : ℕ) : ℤ) ^ 2 - (r : ℤ) ^ 2 := by
      push_cast
      exact ⟨q * (q * d + 2 * r), by ring⟩
    have hiff : (d : ℤ) ∣ m - (((q * d + r : ℕ) : ℤ)) ^ 2 ↔ (d : ℤ) ∣ m - (r : ℤ) ^ 2 := by
      constructor
      · intro h'; have := dvd_add h' h; convert this using 1; ring
      · intro h'; have := dvd_sub h' h; convert this using 1; ring
    simp only [hiff]
  simp only [hin, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Orthogonality: `∑_{j < L} e(jB/L) = L [L ∣ B]`. -/
theorem sum_exp_orthogonality {L : ℕ} (hL : 0 < L) (B : ℤ) :
    ∑ j ∈ range L, cexp (2 * Real.pi * I * j * B / L) =
      if (L : ℤ) ∣ B then (L : ℂ) else 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set ζ := cexp (2 * Real.pi * I * B / L) with hζ
  have hpow : ∀ j : ℕ, cexp (2 * Real.pi * I * j * B / L) = ζ ^ j := by
    intro j; rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    have : ζ = 1 := by
      rw [hζ, ht]; push_cast
      rw [show 2 * Real.pi * I * (L * t) / L = t * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      apply h
      refine ⟨t, ?_⟩
      have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have : (B : ℂ) = L * t := by
        field_simp at ht
        linear_combination ht
      exact_mod_cast this
    have hζL : ζ ^ L = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (L : ℂ) * (2 * Real.pi * I * B / L) = B * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I B
    rw [geom_sum_eq hζ1, hζL, sub_self, zero_div]

/-- Sum over residues coprime to `c`, by Möbius inversion: for `c ∣ M`,
`∑_{r < M, (r, c) = 1} e(rB/M) = ∑_{e ∣ c} μ(e) (M/e) [(M/e) ∣ B]`. -/
theorem sum_coprime_exp {c M : ℕ} (hc : 0 < c) (hcM : c ∣ M) (hM : 0 < M) (B : ℤ) :
    ∑ r ∈ (range M).filter (fun r => Nat.Coprime r c),
        cexp (2 * Real.pi * I * r * B / M) =
      ∑ e ∈ c.divisors, (μ e : ℂ) *
        (if ((M / e : ℕ) : ℤ) ∣ B then ((M / e : ℕ) : ℂ) else 0) := by
  set g : ℕ → ℂ := fun r => cexp (2 * Real.pi * I * r * B / M) with hg
  have hcop : ∀ r : ℕ, (if Nat.Coprime r c then (1 : ℂ) else 0) =
      ∑ e ∈ c.divisors.filter (· ∣ r), (μ e : ℂ) := by
    intro r
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd r c)) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at h1
    have hdiv : (Nat.gcd r c).divisors = c.divisors.filter (· ∣ r) := by
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hc.ne'⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right r hc).ne'⟩
    rw [← hdiv]
    have : (∑ e ∈ (Nat.gcd r c).divisors, (μ e : ℂ)) =
        ((∑ e ∈ (Nat.gcd r c).divisors, μ e : ℤ) : ℂ) := by push_cast; rfl
    rw [this, h1]
    by_cases h : Nat.gcd r c = 1
    · simp [Nat.Coprime, h]
    · simp [Nat.Coprime, h, ArithmeticFunction.one_apply_ne h]
  rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun r _ => show (if Nat.Coprime r c then g r else 0) =
      (∑ e ∈ c.divisors.filter (· ∣ r), (μ e : ℂ)) * g r by
        rw [← hcop r]; split_ifs <;> simp)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm' (t' := c.divisors) (s' := fun e => (range M).filter (e ∣ ·))
    (by intro r e; simp only [Finset.mem_filter, Finset.mem_range]; tauto)]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have heM : e ∣ M := (Nat.dvd_of_mem_divisors he).trans hcM
  rw [← Finset.mul_sum]
  congr 1
  obtain ⟨k, hk⟩ := heM
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; omega
    · exact h
  have hMe : M / e = k := by rw [hk, Nat.mul_div_cancel_left _ he0]
  rw [hMe, ← sum_exp_orthogonality hk0 B, Finset.sum_filter,
    show M = k * e by rw [hk, mul_comm], sum_range_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_eq_single 0]
  · simp only [add_zero, dvd_mul_left, ite_true, hg]
    congr 1
    push_cast
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [hk]; push_cast
    field_simp
  · intro t ht ht0
    have : ¬ e ∣ q * e + t := by
      intro h
      have h2 : e ∣ t := (Nat.dvd_add_right (dvd_mul_left e q)).mp h
      have := Finset.mem_range.mp ht
      exact ht0 (Nat.eq_zero_of_dvd_of_lt h2 this)
    simp [this]
  · intro h; simp at h; omega

/-! ### Multiplicativity -/

theorem rootCountFn_eq_card (m : ℤ) (d : ℕ) [NeZero d] :
    rootCountFn m d = (Finset.univ.filter (fun y : ZMod d => y ^ 2 = (m : ZMod d))).card := by
  rw [rootCountFn]
  refine Finset.card_bij' (fun y _ => (y : ZMod d)) (fun y _ => y.val) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hy ⊢
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - (y : ℤ) ^ 2) d).mpr hy.2
    push_cast at this
    linear_combination -this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨ZMod.val_lt y, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hy, sub_self]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    exact ZMod.val_natCast_of_lt hy.1
  · intro y _
    exact ZMod.natCast_zmod_val y

theorem rootCountFn_mul (m : ℤ) {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    rootCountFn m (a * b) = rootCountFn m a * rootCountFn m b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [rootCountFn_eq_card, rootCountFn_eq_card, rootCountFn_eq_card]
  simp only [← Fintype.card_subtype]
  rw [← Fintype.card_prod]
  refine Fintype.card_congr ?_
  let e := ZMod.chineseRemainder hab
  refine (e.toEquiv.subtypeEquiv (q := fun p : ZMod a × ZMod b =>
      p.1 ^ 2 = (m : ZMod a) ∧ p.2 ^ 2 = (m : ZMod b)) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun y : ZMod a => y ^ 2 = (m : ZMod a))
      (q := fun y : ZMod b => y ^ 2 = (m : ZMod b)))
  intro y
  have hm : e (m : ZMod (a * b)) = ((m : ZMod a), (m : ZMod b)) := by
    rw [map_intCast]; rfl
  constructor
  · intro h
    have := congrArg e h
    rw [map_pow, hm] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    apply e.injective
    rw [map_pow, hm]
    exact Prod.ext h1 h2

theorem rootCountArith_isMultiplicative (m : ℤ) : (rootCountArith m).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · simp [rootCountArith_apply, rootCountFn]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [Nat.coprime_zero_left] at hab; subst hab; simp [rootCountArith_apply, rootCountFn]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [Nat.coprime_zero_right] at hab; subst hab; simp [rootCountArith_apply, rootCountFn]
    simp only [rootCountArith_apply, rootCountFn_mul m hab ha hb]
    push_cast; rfl

theorem beta_isMultiplicative (m : ℤ) : (beta m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (rootCountArith_isMultiplicative m)


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
