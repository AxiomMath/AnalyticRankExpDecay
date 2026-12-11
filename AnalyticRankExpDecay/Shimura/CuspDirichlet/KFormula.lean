module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount
public import AnalyticRankExpDecay.Shimura.Eisenstein.CuspCoset

import AnalyticRankExpDecay.Shimura.CuspDirichlet.Gauss

/-!
# The Kloosterman-type sums at the cusp `∞`, and the vanishing of `β_m` at high prime powers

For `σ = 1`, `n ≡ 3 (mod 4)` and `c ≥ 1`,

`K_1(ℓ, c) = [N ∣ c] [H ∣ ℓ] e^{πi/4} (c/√(2c)) β_{ℓ/H}(c)`.

The multiplier is `ψ_1(c, r) = j(c, r)⁻¹ = e^{πi/4} G(-r, c)/√(2c)` by the Gauss sum formula of
`CuspDirichlet/Gauss.lean`, and summing over the residues coprime to `c` (Möbius inversion,
`sum_coprime_exp`) turns the double sum into the root count `ρ_m`. The same computation gives,
for `4 ∣ d`, `d β_m(d) = √(2d) e^{-πi/4} ∑_{r < d, (r,d)=1} e(rm/d) j(d, r)⁻¹`; since the summand
is periodic in `r` with period `4p` (resp. `8`), this forces `β_m(4p^a) = 0` for `p^{a-1} ∤ m` and
`β_m(2^a) = 0` for `2^{a-3} ∤ m`.

## Main results

* `multJ_inv_eq`: `j(c, r)⁻¹ = e^{πi/4} G(-r, c)/√(2c)`.
* `cuspK_one`: the formula for `K_1(ℓ, c)` above.
* `beta_gauss`: `β_m(d)` as a sum of multipliers.
* `beta_four_mul_prime_pow_eq_zero`, `beta_two_pow_eq_zero`: the vanishing of `β_m`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped ArithmeticFunction.Moebius MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-! ### The multiplier on `Γ₀(4)` rows -/

theorem odd_of_four_dvd_coprime {c r : ℤ} (hc : 4 ∣ c) (hcr : IsCoprime c r) : Odd r := by
  rcases Int.even_or_odd r with ⟨t, ht⟩ | h
  · exfalso
    have h2c : (2 : ℤ) ∣ c := (show (2 : ℤ) ∣ 4 by norm_num).trans hc
    have h2r : (2 : ℤ) ∣ r := ⟨t, by rw [ht]; ring⟩
    have := hcr.isUnit_of_dvd' h2c h2r
    rcases Int.isUnit_iff.mp this with h | h <;> norm_num at h
  · exact h

theorem multJ_pow_four {c r : ℤ} (hc : 4 ∣ c) (hcr : IsCoprime c r) : multJ c r ^ 4 = 1 := by
  have hodd := odd_of_four_dvd_coprime hc hcr
  have hk : TauCeti.kroneckerSym c r = 1 ∨ TauCeti.kroneckerSym c r = -1 := by
    have hg : c.gcd r = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcr
    have hne : TauCeti.kroneckerSym c r ≠ 0 := by
      rw [Ne, TauCeti.kroneckerSym_eq_zero_iff]; exact not_not.mpr hg
    rcases TauCeti.kroneckerSym_trichotomy c r with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have he : shimuraEps r = 1 ∨ shimuraEps r = Complex.I := by
    rw [shimuraEps]
    have : r % 4 = 1 ∨ r % 4 = 3 := by
      obtain ⟨t, rfl⟩ := hodd; omega
    rcases this with h | h <;> simp [h]
  rw [multJ]
  rcases hk with h | h <;> rcases he with h' | h' <;> simp [h, h', pow_succ]

theorem multJ_ne_zero {c r : ℤ} (hc : 4 ∣ c) (hcr : IsCoprime c r) : multJ c r ≠ 0 := by
  intro h; have := multJ_pow_four hc hcr; rw [h] at this; norm_num at this

/-- `ψ_1(c, r) = j(c, r)⁻¹` when `n ≡ 3 (mod 4)`. -/
theorem psiCusp_one {n : ℤ} (hn : n % 4 = 3) {c r : ℤ} (hc : 4 ∣ c) (hcr : IsCoprime c r) :
    psiCusp n 1 (c, r) = (multJ c r)⁻¹ := by
  have hrow : rowInv 1 (c, r) = (c, r) := by
    simp [rowInv, Matrix.SpecialLinearGroup.coe_one]
  rw [psiCusp, hrow]
  dsimp only
  set u := multJ c r
  have hu4 : u ^ 4 = 1 := multJ_pow_four hc hcr
  have hu0 : u ≠ 0 := multJ_ne_zero hc hcr
  have hnorm : ‖u‖ = 1 := by
    have : ‖u‖ ^ 4 = 1 := by rw [← norm_pow, hu4, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hconj : starRingEnd ℂ u = u⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  rw [hconj, inv_zpow', neg_neg]
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j + 3 := ⟨n / 4, by omega⟩
  rw [hj, zpow_add₀ hu0, zpow_mul, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, hu4,
    one_zpow, one_mul, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
  field_simp
  linear_combination hu4

/-- `j(c, r)⁻¹ = e^{πi/4} G(-r, c)/√(2c)`. -/
theorem multJ_inv_eq {c : ℕ} (hc : 4 ∣ c) (hc0 : 0 < c) {r : ℤ} (hcr : IsCoprime (c : ℤ) r) :
    (multJ c r)⁻¹ = cexp (Real.pi * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ *
      ∑ y ∈ range c, cexp (2 * Real.pi * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) := by
  have h := multJ_mul_gaussSum hc hc0 hcr
  have hu0 : multJ c r ≠ 0 := multJ_ne_zero (by exact_mod_cast hc) hcr
  have hs : ((√(2 * c) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; have : (0 : ℝ) < 2 * c := by positivity
    positivity
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [show cexp (Real.pi * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ *
      (∑ y ∈ range c, cexp (2 * Real.pi * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c)) * multJ c r =
      ((√(2 * c) : ℝ) : ℂ)⁻¹ * (multJ c r * cexp (Real.pi * I / 4) *
        ∑ y ∈ range c, cexp (2 * Real.pi * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c)) by ring, h,
    inv_mul_cancel₀ hs]

/-! ### The double sum -/

theorem beta_apply_eq_sum (m : ℤ) (c : ℕ) :
    beta m c = ∑ e ∈ c.divisors, (μ e : ℤ) * (rootCountFn m (c / e) : ℤ) := by
  rw [beta, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => μ a * rootCountArith m b)]
  rfl

/-- `∑_{r < Hc, (r,c)=1} ∑_{y < c} e(-r y²/c) e(ℓ r/(Hc)) = [H ∣ ℓ] Hc β_{ℓ/H}(c)`. -/
theorem sum_coprime_gauss {c H : ℕ} (hc : 0 < c) (hH : 0 < H) (ℓ : ℤ) :
    ∑ r ∈ (range (H * c)).filter (fun r => Nat.Coprime r c),
        (∑ y ∈ range c, cexp (2 * Real.pi * I * (-((r : ℤ) : ℂ)) * (y : ℂ) ^ 2 / c)) *
          cexp (2 * Real.pi * I * ℓ * r / ((H : ℂ) * c)) =
      if (H : ℤ) ∣ ℓ then ((H * c : ℕ) : ℂ) * (beta (ℓ / H) c : ℂ) else 0 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hM : 0 < H * c := Nat.mul_pos hH hc
  -- combine the exponentials
  have hcomb : ∀ r y : ℕ, cexp (2 * Real.pi * I * (-((r : ℤ) : ℂ)) * (y : ℂ) ^ 2 / c) *
      cexp (2 * Real.pi * I * ℓ * r / ((H : ℂ) * c)) =
      cexp (2 * Real.pi * I * r * ((ℓ - H * y ^ 2 : ℤ) : ℂ) / ((H * c : ℕ) : ℂ)) := by
    intro r y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [Finset.sum_mul, hcomb]
  rw [Finset.sum_comm]
  simp_rw [sum_coprime_exp hc (dvd_mul_left c H) hM]
  rw [Finset.sum_comm]
  -- the count over `y`
  have hcount : ∀ e ∈ c.divisors, (∑ y ∈ range c,
      (μ e : ℂ) * (if (((H * c) / e : ℕ) : ℤ) ∣ ℓ - H * (y : ℤ) ^ 2 then
        (((H * c) / e : ℕ) : ℂ) else 0)) =
      if (H : ℤ) ∣ ℓ then (μ e : ℂ) * (H * c : ℕ) * (rootCountFn (ℓ / H) (c / e) : ℂ) else 0 := by
    intro e he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have hec : e ∣ c := Nat.dvd_of_mem_divisors he
    have hce : (H * c) / e = H * (c / e) := Nat.mul_div_assoc H hec
    rw [hce]
    split_ifs with hℓ
    · obtain ⟨m', rfl⟩ := hℓ
      have hdiv : ∀ y : ℕ, ((H * (c / e) : ℕ) : ℤ) ∣ H * m' - H * (y : ℤ) ^ 2 ↔
          ((c / e : ℕ) : ℤ) ∣ m' - (y : ℤ) ^ 2 := by
        intro y
        rw [show (H : ℤ) * m' - H * (y : ℤ) ^ 2 = H * (m' - (y : ℤ) ^ 2) by ring]
        push_cast
        exact mul_dvd_mul_iff_left (by exact_mod_cast hH.ne')
      simp_rw [hdiv]
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
        card_filter_dvd_sub_sq m' (Nat.div_dvd_of_dvd hec), Nat.div_div_self hec hc.ne',
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hH.ne')]
      rw [nsmul_eq_mul]
      push_cast
      rw [Nat.cast_div hec (by exact_mod_cast he0.ne')]
      have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
      field_simp
    · have hno : ∀ y : ℕ, ¬ ((H * (c / e) : ℕ) : ℤ) ∣ ℓ - H * (y : ℤ) ^ 2 := by
        intro y h
        apply hℓ
        have h1 : (H : ℤ) ∣ ((H * (c / e) : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
        have := dvd_add (h1.trans h) (dvd_mul_right (H : ℤ) ((y : ℤ) ^ 2))
        simpa using this
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [ite_eq_right (hno y), mul_zero]
  rw [Finset.sum_congr rfl hcount]
  split_ifs with hℓ
  · rw [beta_apply_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => by ring)
  · simp

theorem mem_rowsPos_one {N : ℕ} {c r : ℤ} (hc : 0 < c) :
    (c, r) ∈ rowsPos N 1 ↔ IsCoprime c r ∧ (N : ℤ) ∣ c := by
  have hrow : rowInv 1 (c, r) = (c, r) := by
    simp [rowInv, Matrix.SpecialLinearGroup.coe_one]
  simp only [rowsPos, Set.mem_ofPred_eq, hrow]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl hc, h1, h2⟩

/-- **The sums `K_1(ℓ, c)` at the cusp `∞`**. -/
theorem cuspK_one {N : ℕ} (hN : 4 ∣ N) (hN0 : 0 < N) {n : ℤ} (hn : n % 4 = 3) (ℓ : ℤ)
    {c : ℕ} (hc : 0 < c) :
    cuspK N n 1 ℓ c =
      if (N : ℤ) ∣ c ∧ (cuspPeriod N : ℤ) ∣ ℓ then
        cexp (Real.pi * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ * c * (beta (ℓ / cuspPeriod N) c : ℂ)
      else 0 := by
  have hH : 0 < cuspPeriod N := by unfold cuspPeriod; omega
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  rw [cuspK]
  by_cases hNc : (N : ℤ) ∣ c
  · have h4c : 4 ∣ c := by
      have : (4 : ℤ) ∣ c := (by exact_mod_cast hN : (4 : ℤ) ∣ N).trans hNc
      exact_mod_cast this
    have hmem : ∀ r : ℕ, ((c : ℤ), (r : ℤ)) ∈ rowsPos N 1 ↔ Nat.Coprime r c := by
      intro r
      rw [mem_rowsPos_one hc', Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast,
        Nat.coprime_comm]
      simp [hNc, Nat.Coprime]
    simp_rw [hmem]
    rw [← Finset.sum_filter]
    have hpsi : ∀ r ∈ (range (cuspPeriod N * c)).filter (fun r => Nat.Coprime r c),
        psiCusp n 1 ((c : ℤ), (r : ℤ)) *
          cexp (2 * Real.pi * I * ℓ * r / ((cuspPeriod N : ℂ) * c)) =
        cexp (Real.pi * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ *
          ((∑ y ∈ range c, cexp (2 * Real.pi * I * (-((r : ℤ) : ℂ)) * (y : ℂ) ^ 2 / c)) *
            cexp (2 * Real.pi * I * ℓ * r / ((cuspPeriod N : ℂ) * c))) := by
      intro r hr
      have hcop : IsCoprime (c : ℤ) (r : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
        exact (Nat.coprime_comm.mp (Finset.mem_filter.mp hr).2)
      rw [psiCusp_one hn (by exact_mod_cast h4c) hcop, multJ_inv_eq h4c hc hcop]
      ring
    rw [Finset.sum_congr rfl hpsi, ← Finset.mul_sum, sum_coprime_gauss hc hH ℓ]
    have hH' : (cuspPeriod N : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    by_cases hℓ : (cuspPeriod N : ℤ) ∣ ℓ
    · rw [ite_eq_left hℓ, ite_eq_left ⟨hNc, hℓ⟩]
      push_cast
      field_simp
    · rw [ite_eq_right hℓ, ite_eq_right (fun h => hℓ h.2)]
      simp
  · have hno : ∀ r : ℕ, ((c : ℤ), (r : ℤ)) ∉ rowsPos N 1 := by
      intro r h
      exact hNc ((mem_rowsPos_one hc').mp h).2
    simp [hno, hNc]

/-! ### `β_m` as a sum of multipliers, and its vanishing at high prime powers -/

/-- For `4 ∣ d`: `d β_m(d) = √(2d) e^{-πi/4} ∑_{r < d, (r,d)=1} e(mr/d) j(d, r)⁻¹`. -/
theorem beta_gauss (m : ℤ) {d : ℕ} (hd : 4 ∣ d) (hd0 : 0 < d) :
    (d : ℂ) * (beta m d : ℂ) = ((√(2 * d) : ℝ) : ℂ) * (cexp (Real.pi * I / 4))⁻¹ *
      ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d),
        cexp (2 * Real.pi * I * m * r / d) * (multJ d r)⁻¹ := by
  have h := sum_coprime_gauss hd0 one_pos m
  simp only [Nat.cast_one, one_mul, isUnit_one.dvd, ite_true, Int.ediv_one, one_mul] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hcop : IsCoprime (d : ℤ) (r : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_comm.mp (Finset.mem_filter.mp hr).2)
  have hg := multJ_mul_gaussSum hd hd0 hcop
  have hu0 : multJ d r ≠ 0 := multJ_ne_zero (by exact_mod_cast hd) hcop
  have he0 : cexp (Real.pi * I / 4) ≠ 0 := Complex.exp_ne_zero _
  rw [← hg]
  field_simp

/-- A sum of a `P`-periodic function against `e(mr/(QP))` over `r < QP` vanishes if `Q ∤ m`. -/
theorem sum_periodic_exp_eq_zero {f : ℕ → ℂ} {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hf : ∀ r, f (r + P) = f r) (m : ℤ) (hm : ¬ (Q : ℤ) ∣ m) :
    ∑ r ∈ range (Q * P), f r * cexp (2 * Real.pi * I * m * r / ((Q * P : ℕ) : ℂ)) = 0 := by
  have hfq : ∀ q r, f (q * P + r) = f r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, show q * P + P + r = (q * P + r) + P by ring, hf, ih]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [sum_range_mul]
  have : ∀ q r : ℕ, f (q * P + r) * cexp (2 * Real.pi * I * m * ((q * P + r : ℕ) : ℂ) /
      ((Q * P : ℕ) : ℂ)) = (f r * cexp (2 * Real.pi * I * m * r / ((Q * P : ℕ) : ℂ))) *
        cexp (2 * Real.pi * I * q * m / Q) := by
    intro q r
    rw [hfq, mul_assoc (f r), ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_orthogonality hQ m, ite_eq_right hm, mul_zero,
    Finset.sum_const_zero]

/-- Vanishing of `β_m(d)` from a period `P ∣ d` of the multiplier with `d/P ∤ m`. -/
theorem beta_eq_zero_of_periodic (m : ℤ) {d P : ℕ} (hd : 4 ∣ d) (hd0 : 0 < d) (hP : 0 < P)
    (hPd : P ∣ d) (hcop : ∀ r, Nat.Coprime (r + P) d ↔ Nat.Coprime r d)
    (hmul : ∀ r, Nat.Coprime r d → multJ d ((r + P : ℕ) : ℤ) = multJ d r)
    (hm : ¬ ((d / P : ℕ) : ℤ) ∣ m) : beta m d = 0 := by
  have hQ : 0 < d / P := Nat.div_pos (Nat.le_of_dvd hd0 hPd) hP
  set f : ℕ → ℂ := fun r => if Nat.Coprime r d then (multJ d r)⁻¹ else 0 with hf
  have hfP : ∀ r, f (r + P) = f r := by
    intro r
    simp only [hf, hcop r]
    split_ifs with h
    · rw [hmul r h]
    · rfl
  have hsum := sum_periodic_exp_eq_zero hP hQ hfP m hm
  rw [Nat.div_mul_cancel hPd] at hsum
  have hg := beta_gauss m hd hd0
  have hrhs : ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d),
      cexp (2 * Real.pi * I * m * r / d) * (multJ d r)⁻¹ =
      ∑ r ∈ range d, f r * cexp (2 * Real.pi * I * m * r / ((d : ℕ) : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [hf]
    split_ifs <;> ring
  rw [hrhs, hsum, mul_zero] at hg
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have : (beta m d : ℂ) = 0 := by
    rcases mul_eq_zero.mp hg with h | h
    · exact absurd h hd'
    · exact h
  exact_mod_cast this

theorem shimuraEps_add_four_mul (r t : ℤ) : shimuraEps (r + 4 * t) = shimuraEps r := by
  unfold shimuraEps
  have : (r + 4 * t) % 4 = r % 4 := by omega
  rw [this]

/-- `β_m(4p^a) = 0` if `p^{a-1} ∤ m` (`p` an odd prime, `a ≥ 1`). -/
theorem beta_four_mul_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {a : ℕ}
    (ha : 1 ≤ a) {m : ℤ} (hm : ¬ ((p ^ (a - 1) : ℕ) : ℤ) ∣ m) : beta m (4 * p ^ a) = 0 := by
  have hp0 : 0 < p := hp.pos
  have hd0 : 0 < 4 * p ^ a := by positivity
  have hPd : 4 * p ∣ 4 * p ^ a := mul_dvd_mul_left 4 (dvd_pow_self p (by omega))
  refine beta_eq_zero_of_periodic m (dvd_mul_right 4 _) hd0 (by positivity) hPd ?_ ?_ ?_
  · intro r
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega),
      Nat.coprime_pow_right_iff (by omega)]
    rw [show r + 4 * p = r + p * 4 by ring, Nat.coprime_add_mul_right_left]
    rw [show r + p * 4 = r + 4 * p by ring, Nat.coprime_add_mul_right_left]
  · intro r hr
    have hrp : Nat.Coprime r p :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 4) hr
    have hrp' : Nat.Coprime (r + 4 * p) p := by
      rw [Nat.coprime_add_mul_right_left]; exact hrp
    set ε := a % 2
    set j := a / 2
    have hdec : ((4 * p ^ a : ℕ) : ℤ) = (4 * (p : ℤ) ^ ε) * ((p : ℤ) ^ j) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    have hu : ((p : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp0.ne')
    have hgcd : ∀ x : ℕ, Nat.Coprime x p → ((p : ℤ) ^ j).gcd (x : ℤ) = 1 := by
      intro x hx
      rw [← Int.isCoprime_iff_gcd_eq_one]
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact Nat.coprime_comm.mp hx
    have hD4 : (4 * (p : ℤ) ^ ε) ≡ 0 [ZMOD 4] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)
    have hDdvd : (4 * (p : ℤ) ^ ε) ∣ 4 * p := by
      apply mul_dvd_mul_left
      have : ε ≤ 1 := by omega
      calc (p : ℤ) ^ ε ∣ (p : ℤ) ^ 1 := pow_dvd_pow _ this
        _ = p := pow_one _
    have hmod : (((r + 4 * p : ℕ) : ℤ)) % (4 * (p : ℤ) ^ ε) = (r : ℤ) % (4 * (p : ℤ) ^ ε) := by
      obtain ⟨k, hk⟩ := hDdvd
      push_cast
      rw [hk, Int.add_mul_emod_self_left]
    unfold multJ
    rw [hdec, TauCeti.kroneckerSym_mul_sq hu (hgcd _ hrp'),
      TauCeti.kroneckerSym_mul_sq hu (hgcd _ hrp),
      TauCeti.kroneckerSym_mod_right' (Or.inl hD4) hmod]
    congr 2
    push_cast
    exact shimuraEps_add_four_mul r p
  · have h4 : 4 * p ^ a = p ^ (a - 1) * (4 * p) := by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h4, Nat.mul_div_cancel _ (by positivity)]
    exact hm

/-- `β_m(2^a) = 0` if `2^{a-3} ∤ m` (`a ≥ 3`). -/
theorem beta_two_pow_eq_zero {a : ℕ} (ha : 3 ≤ a) {m : ℤ} (hm : ¬ ((2 ^ (a - 3) : ℕ) : ℤ) ∣ m) :
    beta m (2 ^ a) = 0 := by
  have hd0 : 0 < 2 ^ a := by positivity
  have h4 : 4 ∣ 2 ^ a := by
    rw [show a = 2 + (a - 2) by omega, pow_add]; exact dvd_mul_right _ _
  have hPd : 8 ∣ 2 ^ a := by
    rw [show a = 3 + (a - 3) by omega, pow_add]; exact dvd_mul_right _ _
  refine beta_eq_zero_of_periodic m h4 hd0 (by norm_num) hPd ?_ ?_ ?_
  · intro r
    rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_pow_right_iff (by omega),
      show r + 8 = r + 4 * 2 by ring, Nat.coprime_add_mul_right_left]
  · intro r hr
    have hr2 : Nat.Coprime r 2 := (Nat.coprime_pow_right_iff (by omega) r 2).mp hr
    have hr2' : Nat.Coprime (r + 8) 2 := by
      rw [show r + 8 = r + 4 * 2 by ring, Nat.coprime_add_mul_right_left]; exact hr2
    set ε := a % 2
    set j := a / 2
    have hdec : ((2 ^ a : ℕ) : ℤ) = (4 * (2 : ℤ) ^ ε) * ((2 : ℤ) ^ (j - 1)) ^ 2 := by
      push_cast
      rw [← pow_mul, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega
    have hu : ((2 : ℤ) ^ (j - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hgcd : ∀ x : ℕ, Nat.Coprime x 2 → ((2 : ℤ) ^ (j - 1)).gcd (x : ℤ) = 1 := by
      intro x hx
      rw [← Int.isCoprime_iff_gcd_eq_one]
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast Nat.coprime_comm.mp hx
    have hD4 : (4 * (2 : ℤ) ^ ε) ≡ 0 [ZMOD 4] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)
    have hDdvd : (4 * (2 : ℤ) ^ ε) ∣ 8 := by
      have : ε ≤ 1 := by omega
      calc (4 * (2 : ℤ) ^ ε) ∣ 4 * 2 ^ 1 := mul_dvd_mul_left 4 (pow_dvd_pow _ this)
        _ = 8 := by norm_num
    have hmod : (((r + 8 : ℕ) : ℤ)) % (4 * (2 : ℤ) ^ ε) = (r : ℤ) % (4 * (2 : ℤ) ^ ε) := by
      obtain ⟨k, hk⟩ := hDdvd
      push_cast
      rw [hk, Int.add_mul_emod_self_left]
    unfold multJ
    rw [hdec, TauCeti.kroneckerSym_mul_sq hu (hgcd _ hr2'),
      TauCeti.kroneckerSym_mul_sq hu (hgcd _ hr2),
      TauCeti.kroneckerSym_mod_right' (Or.inl hD4) hmod]
    congr 2
    push_cast
    exact shimuraEps_add_four_mul r 2
  · have h8 : 2 ^ a = 2 ^ (a - 3) * 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel ha]
    rw [h8, Nat.mul_div_cancel _ (by norm_num)]
    exact hm


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
