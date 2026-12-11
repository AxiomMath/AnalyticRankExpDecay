module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.RegularizedPole
public import AnalyticRankExpDecay.Shimura.ZeroOrder.CuspSeries

import AnalyticRankExpDecay.Shimura.RankinSelberg.Newform

/-!
# Multiplicativity of the theta pieces and the order of `Rr` at `s = 0`

Let `g` be a newform of level `q` and `ω = ω(q)`. For `M ∣ q` let `Λ_M` be the completed Mellin
transform of the theta piece of `g` at `M` (`thetaL`), so that `Λ_M = Λ₀_M - P/s - P/(1 - s)` with
`Λ₀_M` entire (`thetaL₀`) and `P = gamma0PeterssonSelf ≠ 0` the Petersson norm. The regularized
Rankin–Selberg function `Rr = entireRankinSelbergReg` is
`Rr(s) = c(s) s (s - 1) ∑_{d ∣ q} μ(d) d^{-s} Λ_{q/d}(s)` with an entire prefactor `c` (`cFac`).

The theta pieces are *multiplicative* (`ThetaMultiplicative`) if
`Λ_M Λ_{M'} = Λ_{(M, M')} Λ_{[M, M']}`. Then the Möbius sum factors as
`Λ_q ∏_{p ∣ q} (1 - p^{-s} Λ_{q/p}/Λ_q)`; each factor is `s` times a function analytic at `0`, and
`s Λ_q(s)` is analytic with value `-P ≠ 0` there. Hence `Rr` vanishes to order at least `ω` at `0`.

## Main definitions

* `thetaL`, `thetaL₀`: `Λ_M` and its entire part `Λ₀_M`.
* `ThetaMultiplicative`: multiplicativity of `M ↦ Λ_M` on the divisors of `q`.

## Main results

* `exists_prod_one_sub_cpow_eq`: `∏_{p ∈ S} (1 - p^{-w}) = w^{#S} E(w)` with `E` entire, `E(0) ≠ 0`.
* `gamma0PeterssonSelf_ne_zero`: the Petersson norm of `g` is nonzero.
* `rsReg_eq_sum_moebius_thetaL`: `Rr = c(s) s (s - 1) ∑_{d ∣ q} μ(d) d^{-s} Λ_{q/d}(s)` off
  `s = 0, 1`.
* `rsReg_vanishes_of_multiplicative`: `Rr(s) = s^ω h(s)` near `0`, `h` continuous at `0`.
-/

@[expose] public noncomputable section

open Complex Filter Topology AnalyticRankExpDecay AnalyticRankExpDecay.Shimura.RankinSelberg

namespace AnalyticRankExpDecay.Shimura.ZeroOrder

/-! ### Simple zeros of `1 - n^{-s}` at `s = 0` -/

/-- `1 - n^{-w} = w · e(w)` with `e` entire and `e(0) = log n ≠ 0`. -/
theorem exists_one_sub_cpow_eq_mul {n : ℕ} (hn : 1 < n) :
    ∃ e : ℂ → ℂ, Differentiable ℂ e ∧ e 0 ≠ 0 ∧ ∀ w : ℂ, 1 - (n : ℂ) ^ (-w) = w * e w := by
  set φ : ℂ → ℂ := fun w => 1 - (n : ℂ) ^ (-w) with hφ
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hφd : Differentiable ℂ φ := fun w =>
    (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hn0))
  have hφ0 : φ 0 = 0 := by simp [hφ]
  refine ⟨dslope φ 0, ?_, ?_, fun w => ?_⟩
  · rw [← differentiableOn_univ]
    exact (differentiableOn_dslope Filter.univ_mem).mpr hφd.differentiableOn
  · rw [dslope_same]
    have hd : HasDerivAt φ (-((n : ℂ) ^ (-(0 : ℂ)) * Complex.log n * (-1))) 0 :=
      ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hn0)).const_sub 1
    rw [hd.deriv]
    simp only [neg_zero, cpow_zero, one_mul, mul_neg, mul_one, neg_neg]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    exact_mod_cast (Real.log_pos (by exact_mod_cast hn)).ne'
  · have h := sub_smul_dslope φ 0 w
    rw [hφ0, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm

/-- `∏_{p ∈ S} (1 - p^{-w}) = w^{#S} E(w)`, `E` entire, `E(0) ≠ 0`, for a set `S` of primes. -/
theorem exists_prod_one_sub_cpow_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ E 0 ≠ 0 ∧
      ∀ w : ℂ, ∏ p ∈ S, (1 - (p : ℂ) ^ (-w)) = w ^ S.card * E w := by
  choose e he using fun p (hp : p ∈ S) => exists_one_sub_cpow_eq_mul (hS p hp).one_lt
  refine ⟨fun w => ∏ p ∈ S.attach, e p.1 p.2 w, ?_, ?_, fun w => ?_⟩
  · intro w
    exact DifferentiableAt.fun_finsetProd (fun p _ => (he p.1 p.2).1 w)
  · exact Finset.prod_ne_zero_iff.mpr (fun p _ => (he p.1 p.2).2.1)
  · rw [← Finset.prod_attach S, ← Finset.card_attach (s := S), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => (he p.1 p.2).2.2 w)

/-! ### The theta pieces -/

/-- `Γ(s)⁻¹ = s Γ(s + 1)⁻¹`, also at `s = 0`. -/
theorem inv_Gamma_eq_mul (s : ℂ) : (Complex.Gamma s)⁻¹ = s * (Complex.Gamma (s + 1))⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Complex.Gamma_zero]
  rw [Complex.Gamma_add_one s hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- `Λ₀` of the theta pair at `M` (`0` for `M = 0`). -/
def thetaL₀ (g : HolomorphicNewform) (M : ℕ) (s : ℂ) : ℂ :=
  if h : 0 < M then (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) M h).Λ₀ s else 0

/-- `Λ₀_M` is entire. -/
theorem differentiable_thetaL₀ (g : HolomorphicNewform) (M : ℕ) :
    Differentiable ℂ (thetaL₀ g M) := by
  unfold thetaL₀
  split_ifs with h
  · exact (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) M h).differentiable_Λ₀
  · exact differentiable_const _

/-- `Λ_M`, the completed Mellin transform of the theta piece at `M` (`0` for `M = 0`). -/
def thetaL (g : HolomorphicNewform) (M : ℕ) (s : ℂ) : ℂ :=
  if h : 0 < M then (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) M h).Λ s else 0

/-- **Multiplicativity of the theta pieces** in the divisor `M ∣ q`. -/
def ThetaMultiplicative (g : HolomorphicNewform) : Prop :=
  ∀ M M' : ℕ, M ∣ level g → M' ∣ level g → ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    thetaL g M s * thetaL g M' s = thetaL g (Nat.gcd M M') s * thetaL g (Nat.lcm M M') s

/-- The Petersson norm of a nonzero cusp form, as a sum over the cosets of `Γ₀(N)`, is nonzero
(positivity of the integrand; `f = 0` on `𝒟` forces `f = 0`, by the identity theorem). -/
theorem gamma0PeterssonSelf_ne_zero (g : HolomorphicNewform) :
    ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) ≠ 0 := by
  have hf_ne : g.f ≠ 0 := by
    intro h0
    have h1 := g.normalized
    have h0' : (g.f : UpperHalfPlane → ℂ) = 0 := by rw [h0]; rfl
    rw [h0'] at h1
    simp [UpperHalfPlane.qExpansion_zero] at h1
  have hpet_eq : ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) =
      CuspForm.peterssonInnerCosets g.f g.f := by
    rw [ThetaRankinSelberg.gamma0PeterssonSelf_def, CuspForm.peterssonInnerCosets_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (UpperHalfPlane.peterssonInner_self_eq_ofReal (g.k : ℤ) ModularGroup.fd _).symm
  rw [hpet_eq]
  exact fun h0 ↦ hf_ne (CuspForm.peterssonInnerCosets_definite g.f h0)

/-! ### The Rankin–Selberg function through the theta pieces -/

/-- The entire prefactor `½ q^{-s} π^s (4π)^{s+k-1} Γ(s+k-1)⁻¹ Γ(s+1)⁻¹`. -/
def cFac (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (g.q : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s *
    (4 * Real.pi : ℂ) ^ (s + (g.k : ℂ) - 1) * (Complex.Gamma (s + (g.k : ℂ) - 1))⁻¹ *
    (Complex.Gamma (s + 1))⁻¹

/-- The prefactor `cFac` is continuous (it is entire). -/
theorem continuous_cFac (g : HolomorphicNewform) : Continuous (cFac g) := by
  have hq0' : (g.q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g.q
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4pi : (4 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  refine Differentiable.continuous (𝕜 := ℂ) (fun s => ?_)
  change DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ)⁻¹ * (g.q : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s *
    (4 * Real.pi : ℂ) ^ (s + (g.k : ℂ) - 1) * (Complex.Gamma (s + (g.k : ℂ) - 1))⁻¹ *
    (Complex.Gamma (s + 1))⁻¹) s
  refine ((((((differentiableAt_const ((2 : ℂ)⁻¹)).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hq0'))).mul
    (differentiableAt_id.const_cpow (Or.inl hpi))).mul
    ((((differentiableAt_id.add_const _).sub_const _)).const_cpow (Or.inl h4pi))).mul
    ?_).mul ?_)
  · exact (Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const _).sub_const _)) s
  · exact (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)) s

/-- `Λ_M = Λ₀_M - P/s - P/(1-s)`. -/
theorem thetaL_eq (g : HolomorphicNewform) {M : ℕ} (hM : 0 < M) (s : ℂ) :
    thetaL g M s = thetaL₀ g M s - (1 / s) * ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) -
      (1 / (1 - s)) * ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) := by
  simp only [thetaL, thetaL₀, dite_eq_left hM, WeakFEPair.Λ, ThetaRankinSelberg.thetaWeakFEPair_f₀,
    ThetaRankinSelberg.thetaWeakFEPair_g₀, ThetaRankinSelberg.thetaWeakFEPair_k,
    ThetaRankinSelberg.thetaWeakFEPair_ε, smul_eq_mul]
  push_cast
  ring

/-- The Möbius expansion of `Rr`:
`Rr = cFac · (s(s-1) ∑ μ(d) d^{-s} Λ₀_{q/d} + P ∑ μ(d) d^{-s})`. -/
theorem rsReg_eq_sum (g : HolomorphicNewform) (s : ℂ) :
    ModularForm.entireRankinSelbergReg (rsForm g) s = cFac g s *
      (s * (s - 1) * ∑ d ∈ g.q.divisors,
          (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * thetaL₀ g (g.q / d) s +
        ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) *
          ∑ d ∈ g.q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) := by
  set P := ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g)
  rw [ModularForm.entireRankinSelbergReg_def]
  have hsum : ∑ d ∈ (g.q).divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) (g.q / d.1)
            (Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q) (Nat.dvd_of_mem_divisors d.2))
              (Nat.pos_of_mem_divisors d.2))).Λ₀ s + P) * (Complex.Gamma s)⁻¹ -
          (s - 1) * P * (Complex.Gamma (s + 1))⁻¹) =
      (Complex.Gamma (s + 1))⁻¹ * (s * (s - 1) * ∑ d ∈ g.q.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * thetaL₀ g (g.q / d) s +
        P * ∑ d ∈ g.q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_attach g.q.divisors]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hpos : 0 < g.q / d.1 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q)
      (Nat.dvd_of_mem_divisors d.2)) (Nat.pos_of_mem_divisors d.2)
    rw [show thetaL₀ g (g.q / d.1) s =
        (ThetaRankinSelberg.thetaWeakFEPair (rsForm g) (g.q / d.1) hpos).Λ₀ s from
          dite_eq_left hpos, inv_Gamma_eq_mul s]
    ring
  rw [hsum, cFac]
  ring

/-- Off `0, 1`: `Rr = cFac · s(s-1) · ∑_{d ∣ q} μ(d) d^{-s} Λ_{q/d}`. -/
theorem rsReg_eq_sum_moebius_thetaL (g : HolomorphicNewform) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ModularForm.entireRankinSelbergReg (rsForm g) s = cFac g s * (s * (s - 1)) *
      ∑ d ∈ g.q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        thetaL g (g.q / d) s := by
  set P := ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g)
  rw [rsReg_eq_sum]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hterm : ∀ d ∈ g.q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
      thetaL g (g.q / d) s =
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * thetaL₀ g (g.q / d) s -
        (1 / s + 1 / (1 - s)) * P * ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) := by
    intro d hd
    have hpos : 0 < g.q / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [thetaL_eq g hpos]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-! ### Multiplicativity in product form -/

/-- For coprime `a, b` with `a b ∣ q`: `(q/a, q/b) = q/(a b)` and `[q/a, q/b] = q`. -/
theorem gcd_lcm_div_of_coprime {q a b : ℕ} (hab : Nat.Coprime a b) (habq : a * b ∣ q) :
    Nat.gcd (q / a) (q / b) = q / (a * b) ∧ Nat.lcm (q / a) (q / b) = q := by
  obtain ⟨c, rfl⟩ := habq
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp_all
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp_all
  have h1 : a * b * c / a = b * c := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ ha]
  have h2 : a * b * c / b = a * c := by
    rw [show a * b * c = b * (a * c) by ring, Nat.mul_div_cancel_left _ hb]
  have h3 : a * b * c / (a * b) = c := Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb)
  rw [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · rw [Nat.gcd_mul_right, Nat.gcd_comm, hab, one_mul]
  · rw [Nat.lcm_mul_right, Nat.lcm_comm, hab.lcm_eq_mul]

/-- For squarefree `d ∣ q` and `Λ_q(s) ≠ 0`: `Λ_{q/d} = Λ_q ∏_{p ∣ d} (Λ_{q/p}/Λ_q)`. -/
theorem thetaL_div_squarefree (g : HolomorphicNewform) (hm : ThetaMultiplicative g)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hq : thetaL g g.q s ≠ 0) :
    ∀ d : ℕ, d ∣ g.q → Squarefree d →
      thetaL g (g.q / d) s / thetaL g g.q s =
        ∏ p ∈ d.primeFactors, (thetaL g (g.q / p) s / thetaL g g.q s) := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ hsq
    have hn1 : n = 1 := by
      by_contra h
      have : p ^ 2 ∣ p ^ n := pow_dvd_pow p (by omega)
      have := hsq p (by rw [← pow_two]; exact this)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
    subst hn1
    rw [pow_one, hp.primeFactors, Finset.prod_singleton]
  | zero => intro _ h; exact absurd h not_squarefree_zero
  | one => intro _ _; simp [Nat.div_one, div_self hq]
  | coprime a b _ _ hab iha ihb =>
    intro hd hsq
    have ha : a ∣ g.q := (Dvd.intro b rfl).trans hd
    have hb : b ∣ g.q := (Dvd.intro_left a rfl).trans hd
    obtain ⟨hgcd, hlcm⟩ := gcd_lcm_div_of_coprime hab hd
    have hmul := hm (g.q / a) (g.q / b) (Nat.div_dvd_of_dvd ha) (Nat.div_dvd_of_dvd hb) s hs0 hs1
    rw [hgcd, hlcm] at hmul
    rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors,
      ← iha ha (Squarefree.of_mul_left hsq), ← ihb hb (Squarefree.of_mul_right hsq)]
    field_simp
    linear_combination -hmul

/-- Under multiplicativity,
`∑_{d ∣ q} μ(d) d^{-s} Λ_{q/d} = Λ_q ∏_{p ∣ q} (1 - p^{-s} Λ_{q/p}/Λ_q)`. -/
theorem sum_moebius_thetaL_eq_prod (g : HolomorphicNewform) (hm : ThetaMultiplicative g)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hq : thetaL g g.q s ≠ 0) :
    ∑ d ∈ g.q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        thetaL g (g.q / d) s =
      thetaL g g.q s * ∏ p ∈ g.q.primeFactors,
        (1 - (p : ℂ) ^ (-s) * (thetaL g (g.q / p) s / thetaL g g.q s)) := by
  set u : ℕ → ℂ := fun p => thetaL g (g.q / p) s / thetaL g g.q s
  let F : ArithmeticFunction ℂ :=
    ⟨fun d => if d = 0 then 0 else (d : ℂ) ^ (-s) * ∏ p ∈ d.primeFactors, u p, by simp⟩
  have hF : ∀ d, d ≠ 0 → F d = (d : ℂ) ^ (-s) * ∏ p ∈ d.primeFactors, u p := fun d hd => by
    simp [F, hd]
  have hFm : F.IsMultiplicative := by
    refine ⟨by simp [hF], fun {m n} hmn => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [F]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    rw [hF _ (mul_ne_zero hm0 hn0), hF _ hm0, hF _ hn0, Nat.cast_mul, natCast_mul_natCast_cpow,
      Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]
    ring
  have h := hFm.prodPrimeFactors_one_sub _ (NeZero.ne g.q)
  have h1 : ∏ p ∈ g.q.primeFactors, (1 - F p) =
      ∏ p ∈ g.q.primeFactors, (1 - (p : ℂ) ^ (-s) * u p) :=
    Finset.prod_congr rfl (fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [hF p hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton])
  rw [← h1, h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  by_cases hsq : Squarefree d
  · have := thetaL_div_squarefree g hm hs0 hs1 hq d (Nat.dvd_of_mem_divisors hd) hsq
    rw [hF d hd0, ← this]
    field_simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- **`Rr` vanishes to order `ω(q)` at `0`** when the theta pieces are multiplicative:
`Rr(s) = s^{ω(q)} h(s)` near `0`, with `h` continuous at `0`. -/
theorem rsReg_vanishes_of_multiplicative (g : HolomorphicNewform) (hm : ThetaMultiplicative g) :
    ∃ h : ℂ → ℂ, ContinuousAt h 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ModularForm.entireRankinSelbergReg (rsForm g) s =
        s ^ (level g).primeFactors.card * h s := by
  change ∃ h : ℂ → ℂ, ContinuousAt h 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ModularForm.entireRankinSelbergReg (rsForm g) s = s ^ g.q.primeFactors.card * h s
  set P := ThetaRankinSelberg.gamma0PeterssonSelf (rsForm g) with hPdef
  have hP : P ≠ 0 := gamma0PeterssonSelf_ne_zero g
  set ω := g.q.primeFactors.card
  have hq0 : 0 < g.q := NeZero.pos g.q
  -- `1 - p^{-w} = w e_p(w)`
  set e : ℕ → ℂ → ℂ := fun p => dslope (fun w : ℂ => 1 - (p : ℂ) ^ (-w)) 0 with he_def
  have he : ∀ p : ℕ, ∀ w : ℂ, 1 - (p : ℂ) ^ (-w) = w * e p w := by
    intro p w
    have h := sub_smul_dslope (fun w : ℂ => 1 - (p : ℂ) ^ (-w)) 0 w
    simp only [neg_zero, cpow_zero, sub_self, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hcpow : ∀ p : ℕ, p ≠ 0 → Continuous (fun w : ℂ => (p : ℂ) ^ (-w)) := fun p hp =>
    (Differentiable.continuous (𝕜 := ℂ) fun w =>
      (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hp)))
  have hec : ∀ p : ℕ, p ≠ 0 → Continuous (e p) := by
    intro p hp
    have hd : Differentiable ℂ (fun w : ℂ => 1 - (p : ℂ) ^ (-w)) := fun w =>
      (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow
        (Or.inl (by exact_mod_cast hp)))
    have : DifferentiableOn ℂ (e p) Set.univ :=
      (differentiableOn_dslope Filter.univ_mem).mpr hd.differentiableOn
    exact (differentiableOn_univ.mp this).continuous
  have hL₀ : ∀ M, Continuous (thetaL₀ g M) := fun M =>
    (differentiable_thetaL₀ g M).continuous
  -- the analytic pieces
  set A : ℂ → ℂ := fun s => s * thetaL₀ g g.q s - P - s * P / (1 - s) with hA_def
  set B : ℕ → ℂ → ℂ := fun p s => thetaL₀ g g.q s -
    (p : ℂ) ^ (-s) * thetaL₀ g (g.q / p) s - P * e p s - P * (s * e p s) / (1 - s)
    with hB_def
  have h1s : ∀ᶠ s in 𝓝 (0 : ℂ), (1 : ℂ) - s ≠ 0 :=
    (continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp)
  have hAc : ContinuousAt A 0 := by
    simp only [hA_def]
    refine ((continuous_id.mul (hL₀ g.q)).sub continuous_const).continuousAt.sub ?_
    exact (continuous_id.mul continuous_const).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by simp)
  have hA0 : A 0 ≠ 0 := by simp [hA_def, hP]
  have hBc : ∀ p ∈ g.q.primeFactors, ContinuousAt (B p) 0 := by
    intro p hp
    have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [hB_def]
    refine ((((hL₀ g.q).sub ((hcpow p hp0).mul (hL₀ _))).sub
      (continuous_const.mul (hec p hp0))).continuousAt).sub ?_
    exact (continuous_const.mul (continuous_id.mul (hec p hp0))).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by simp)
  set h : ℂ → ℂ := fun s => cFac g s * (s - 1) * A s * ∏ p ∈ g.q.primeFactors, (B p s / A s)
    with hh_def
  have hhc : ContinuousAt h 0 := by
    simp only [hh_def]
    refine (((continuous_cFac g).continuousAt.mul
      (continuous_id.sub continuous_const).continuousAt).mul hAc).mul ?_
    exact tendsto_finsetProd _ (fun p hp => (hBc p hp).div hAc hA0)
  refine ⟨h, hhc, ?_⟩
  -- the identity off `0`
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 →
      ModularForm.entireRankinSelbergReg (rsForm g) s = s ^ ω * h s := by
    filter_upwards [h1s, hAc.eventually_ne hA0] with s hs1' hAs hs0
    have hs1 : s ≠ 1 := fun h => hs1' (by rw [h]; ring)
    have hΛq : thetaL g g.q s = A s / s := by
      rw [thetaL_eq g hq0]
      simp only [hA_def]
      field_simp
      ring
    have hq : thetaL g g.q s ≠ 0 := by rw [hΛq]; exact div_ne_zero hAs hs0
    have hfac : ∀ p ∈ g.q.primeFactors,
        1 - (p : ℂ) ^ (-s) * (thetaL g (g.q / p) s / thetaL g g.q s) = s * (B p s / A s) := by
      intro p hp
      have hpos : 0 < g.q / p := Nat.div_pos (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
      have hB : thetaL g g.q s - (p : ℂ) ^ (-s) * thetaL g (g.q / p) s = B p s := by
        rw [thetaL_eq g hq0, thetaL_eq g hpos]
        simp only [hB_def]
        have := he p s
        field_simp
        linear_combination (-(P * (1 - s)) - P * s) * this
      rw [show 1 - (p : ℂ) ^ (-s) * (thetaL g (g.q / p) s / thetaL g g.q s) =
        (thetaL g g.q s - (p : ℂ) ^ (-s) * thetaL g (g.q / p) s) / thetaL g g.q s by
          field_simp, hB, hΛq]
      field_simp
    rw [rsReg_eq_sum_moebius_thetaL g hs0 hs1, sum_moebius_thetaL_eq_prod g hm hs0 hs1 hq,
      Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hΛq]
    simp only [hh_def]
    field_simp
    ring
  -- and at `0`, by continuity
  have hRc : ContinuousAt (ModularForm.entireRankinSelbergReg (rsForm g)) 0 :=
    (differentiable_rsReg g).continuous.continuousAt
  have hRHSc : ContinuousAt (fun s => s ^ ω * h s) 0 :=
    (continuous_pow ω).continuousAt.mul hhc
  have h0 : ModularForm.entireRankinSelbergReg (rsForm g) 0 = (0 : ℂ) ^ ω * h 0 := by
    have hev' : ModularForm.entireRankinSelbergReg (rsForm g) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun s => s ^ ω * h s := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hev] with s hs hs0 using hs hs0
    exact tendsto_nhds_unique (hRc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hRHSc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev'.symm)
  filter_upwards [hev] with s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · exact h0
  · exact hs hs0

end AnalyticRankExpDecay.Shimura.ZeroOrder
