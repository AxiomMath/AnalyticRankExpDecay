module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Bounds

/-!
# Polynomial bounds for the factors of `Zfac`

Each of the four factors of `Zfac N m w` (`CuspDirichlet/Bounds.lean`) is bounded by
`B (1 + |m|)^A (2 + ‖w‖)^A` on every vertical strip: the `N`-part is a sum over the divisors of
`8N|m|` of terms bounded by a power of `|m|`; the Euler factors at `p ∣ N` and the correction
polynomials `R_p` have coefficients bounded by powers of `p ∣ m`; and `(w - 1) L(w, χ₀)` has the
uniform bound of `CuspDirichlet/lFunctionMulSubOne.lean` in the conductor `≤ 4|m|`.

## Main results

* `polyBd_Gfac`, `polyBd_Nfac`, `polyBd_Tfac`, `polyBd_Lfac`: the bound for each factor.
* `polyBd_Zfac`: the bound for `Zfac`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

theorem polyBd_Gfac (N : ℕ) : PolyBd (Gfac N) := by
  intro T
  set T₀ := max T 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  refine ⟨3 + T₀, (8 * N : ℝ) ^ (3 + T₀), by positivity, by positivity, fun m w hw => ?_⟩
  have hwT : -w.re ≤ T₀ := by
    have := neg_abs_le w.re; have := le_max_left T 0; linarith
  set M : ℕ := 8 * N * m.natAbs
  have hterm : ∀ a ∈ M.divisors, ‖betaSmoothPart N m a * (a : ℂ) ^ (-w)‖ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^
      T₀ := by
    intro a ha
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have haM : (a : ℝ) ≤ M := by exact_mod_cast Nat.divisor_le ha
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · calc ‖betaSmoothPart N m a‖ ≤ ‖(beta m a : ℂ)‖ := norm_betaSmoothPart_le N m a
        _ ≤ (a : ℝ) ^ 2 := norm_beta_le m a
        _ ≤ (M : ℝ) ^ 2 := by gcongr
    · calc ‖(a : ℂ) ^ (-w)‖ ≤ (a : ℝ) ^ T₀ := norm_natCast_cpow_neg_le ha1 hwT
        _ ≤ (M : ℝ) ^ T₀ := by gcongr
  have hsum : ‖Gfac N m w‖ ≤ (M : ℝ) ^ (3 + T₀) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · simp only [Gfac, hM, Nat.divisors_zero, sum_empty, norm_zero, CharP.cast_eq_zero, M]
      positivity
    calc ‖Gfac N m w‖ ≤ ∑ a ∈ M.divisors, ‖betaSmoothPart N m a * (a : ℂ) ^ (-w)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ M.divisors, (M : ℝ) ^ 2 * (M : ℝ) ^ T₀ := Finset.sum_le_sum hterm
      _ = (M.divisors.card : ℝ) * ((M : ℝ) ^ 2 * (M : ℝ) ^ T₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((M : ℝ) ^ 2 * (M : ℝ) ^ T₀) := by
        gcongr; exact_mod_cast Nat.card_divisors_le_self M
      _ = (M : ℝ) ^ (3 + T₀) := by
        rw [Real.rpow_add (by exact_mod_cast hM), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; ring
  have hM : (M : ℝ) ≤ 8 * N * (1 + |(m : ℝ)|) := by
    simp only [M]; push_cast
    have := one_le_natAbs_add (m := m)
    gcongr
  calc ‖Gfac N m w‖ ≤ (M : ℝ) ^ (3 + T₀) := hsum
    _ ≤ (8 * N * (1 + |(m : ℝ)|)) ^ (3 + T₀) := by gcongr
    _ = (8 * N : ℝ) ^ (3 + T₀) * (1 + |(m : ℝ)|) ^ (3 + T₀) * 1 := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_one]
    _ ≤ _ := by
        gcongr
        exact Real.one_le_rpow (by linarith [norm_nonneg w]) (by positivity)

theorem polyBd_Nfac (N : ℕ) : PolyBd (Nfac N) := by
  intro T
  set T₀ := max T 0
  refine ⟨0, ∏ p ∈ N.primeFactors, (1 + (p : ℝ) ^ T₀), le_rfl,
    Finset.prod_nonneg (fun p _ => by positivity), fun m w hw => ?_⟩
  have hwT : -w.re ≤ T₀ := by
    have := neg_abs_le w.re; have := le_max_left T 0; linarith
  simp only [Real.rpow_zero, mul_one]
  unfold Nfac
  split_ifs with hm
  · simp only [norm_zero]; exact Finset.prod_nonneg (fun p _ => by positivity)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  calc ‖1 - chiM m hm p * (p : ℂ) ^ (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖chiM m hm p * (p : ℂ) ^ (-w)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 * (p : ℝ) ^ T₀ := by
        rw [norm_one, norm_mul]
        gcongr
        · exact DirichletCharacter.norm_le_one _ _
        · exact norm_natCast_cpow_neg_le hp1 hwT
    _ = _ := by ring

theorem norm_locR_le (m : ℤ) {p : ℕ} (hp : 1 ≤ p) {c X : ℂ} (hc : ‖c‖ ≤ 1) {P : ℝ} (hP : 1 ≤ P)
    (hX : ‖X‖ ≤ P) :
    ‖locR m p c X‖ ≤ ((padicValInt p m : ℝ) + 1) * (p : ℝ) ^ padicValInt p m *
      P ^ padicValInt p m := by
  set v := padicValInt p m
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ∀ i, i ≤ v → (p : ℝ) ^ i ≤ (p : ℝ) ^ v := fun i hi => pow_le_pow_right₀ hp' hi
  have hPpow : ∀ i, i ≤ v → P ^ i ≤ P ^ v := fun i hi => pow_le_pow_right₀ hP hi
  have hXpow : ∀ i, ‖X ^ i‖ ≤ P ^ i := fun i => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hX i
  unfold locR
  split_ifs with hodd
  · calc ‖∑ i ∈ range (v / 2 + 1), (p : ℂ) ^ i * X ^ (2 * i)‖
        ≤ ∑ i ∈ range (v / 2 + 1), ‖(p : ℂ) ^ i * X ^ (2 * i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range (v / 2 + 1), (p : ℝ) ^ v * P ^ v := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi' : i ≤ v / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul (hpow i (by omega)) ((hXpow _).trans (hPpow _ (by omega)))
          (norm_nonneg _) (by positivity)
      _ = ((v / 2 + 1 : ℕ) : ℝ) * ((p : ℝ) ^ v * P ^ v) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((v : ℝ) + 1) * ((p : ℝ) ^ v * P ^ v) := by
        gcongr
        have : v / 2 + 1 ≤ v + 1 := by omega
        exact_mod_cast this
      _ = _ := by ring
  · have hcX : ‖1 - c * X‖ ≤ 2 * P := by
      calc ‖1 - c * X‖ ≤ ‖(1 : ℂ)‖ + ‖c * X‖ := norm_sub_le _ _
        _ ≤ 1 + 1 * P := by
          rw [norm_one, norm_mul]; gcongr
        _ ≤ 2 * P := by linarith
    have hS : ‖∑ i ∈ range (v / 2), (p : ℂ) ^ i * X ^ (2 * i)‖ * ‖1 - c * X‖ ≤
        ((v / 2 : ℕ) : ℝ) * ((p : ℝ) ^ v * (2 * P ^ v)) := by
      calc ‖∑ i ∈ range (v / 2), (p : ℂ) ^ i * X ^ (2 * i)‖ * ‖1 - c * X‖
          ≤ (∑ i ∈ range (v / 2), ‖(p : ℂ) ^ i * X ^ (2 * i)‖) * ‖1 - c * X‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ i ∈ range (v / 2), ‖(p : ℂ) ^ i * X ^ (2 * i)‖ * ‖1 - c * X‖ := Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ range (v / 2), (p : ℝ) ^ v * (2 * P ^ v) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i < v / 2 := Finset.mem_range.mp hi
          rw [norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
          refine mul_le_mul (hpow i (by omega)) ?_ (by positivity) (by positivity)
          calc ‖X ^ (2 * i)‖ * ‖1 - c * X‖ ≤ P ^ (2 * i) * (2 * P) :=
                mul_le_mul (hXpow _) hcX (norm_nonneg _) (by positivity)
            _ = 2 * P ^ (2 * i + 1) := by ring
            _ ≤ 2 * P ^ v := by gcongr; omega
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ‖(∑ i ∈ range (v / 2), (p : ℂ) ^ i * X ^ (2 * i)) * (1 - c * X) +
          (p : ℂ) ^ (v / 2) * X ^ v‖
        ≤ ‖∑ i ∈ range (v / 2), (p : ℂ) ^ i * X ^ (2 * i)‖ * ‖1 - c * X‖ +
          ‖(p : ℂ) ^ (v / 2) * X ^ v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ((v / 2 : ℕ) : ℝ) * ((p : ℝ) ^ v * (2 * P ^ v)) + (p : ℝ) ^ v * P ^ v := by
          gcongr
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul (hpow _ (by omega)) (hXpow _) (norm_nonneg _) (by positivity)
      _ ≤ ((v : ℝ) + 1) * (p : ℝ) ^ v * P ^ v := by
          have : (2 * (v / 2) : ℕ) ≤ v := Nat.mul_div_le v 2
          have h' : 2 * ((v / 2 : ℕ) : ℝ) ≤ v := by exact_mod_cast this
          have hpos : 0 ≤ (p : ℝ) ^ v * P ^ v := by positivity
          nlinarith

theorem natAbs_pow_le_pow (p v : ℕ) (hp : 2 ≤ p) : ((v : ℝ) + 1) ≤ (p : ℝ) ^ v := by
  have h : v + 1 ≤ p ^ v := by
    calc v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
      _ ≤ p ^ v := Nat.pow_le_pow_left hp v
  exact_mod_cast h

theorem polyBd_Tfac (N : ℕ) : PolyBd (Tfac N) := by
  intro T
  set T₀ := max T 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  refine ⟨2 + T₀, 1, by positivity, zero_le_one, fun m w hw => ?_⟩
  have hwT : -w.re ≤ T₀ := by
    have := neg_abs_le w.re; have := le_max_left T 0; linarith
  unfold Tfac
  split_ifs with hm
  · simp only [norm_zero]; positivity
  rw [norm_prod]
  have hloc : ∀ p ∈ badT N m, ‖locR m p (chiM m hm p) ((p : ℂ) ^ (-w))‖ ≤
      (((p ^ padicValInt p m : ℕ) : ℝ)) ^ (2 + T₀) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hP : (1 : ℝ) ≤ (p : ℝ) ^ T₀ := Real.one_le_rpow hp1 hT₀
    refine (norm_locR_le m hpp.one_le (DirichletCharacter.norm_le_one _ _) hP
      (norm_natCast_cpow_neg_le hpp.one_le hwT)).trans ?_
    set v := padicValInt p m
    rw [Real.rpow_add (by exact_mod_cast pow_pos hpp.pos v), Real.rpow_two]
    push_cast
    rw [← Real.rpow_natCast ((p : ℝ) ^ T₀), ← Real.rpow_mul (by positivity), mul_comm T₀,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    gcongr
    calc ((v : ℝ) + 1) * (p : ℝ) ^ v ≤ (p : ℝ) ^ v * (p : ℝ) ^ v := by
          gcongr; exact natAbs_pow_le_pow p v hpp.two_le
      _ = _ := by ring
  calc ∏ p ∈ badT N m, ‖locR m p (chiM m hm p) ((p : ℂ) ^ (-w))‖
      ≤ ∏ p ∈ badT N m, (((p ^ padicValInt p m : ℕ) : ℝ)) ^ (2 + T₀) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hloc
    _ = ((∏ p ∈ badT N m, p ^ padicValInt p m : ℕ) : ℝ) ^ (2 + T₀) := by
        rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    _ ≤ ((m.natAbs : ℕ) : ℝ) ^ (2 + T₀) := by
        gcongr
        have hsub : ∏ p ∈ badT N m, p ^ padicValInt p m ≤
            ∏ p ∈ m.natAbs.primeFactors, p ^ padicValInt p m :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
            (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
        refine hsub.trans (le_of_eq ?_)
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hm)]
        rw [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_congr rfl (fun p hp => by
          rw [padicValInt_eq_factorization (Nat.prime_of_mem_primeFactors hp)])
    _ ≤ (1 + |(m : ℝ)|) ^ (2 + T₀) := by gcongr; exact one_le_natAbs_add
    _ ≤ _ := by
        rw [one_mul]
        conv_lhs => rw [← mul_one ((1 + |(m : ℝ)|) ^ (2 + T₀))]
        gcongr
        exact Real.one_le_rpow (by linarith [norm_nonneg w]) (by positivity)

theorem polyBd_Lfac : PolyBd Lfac := by
  intro T
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_norm_lFunctionMulSubOne_le T
  refine ⟨A, B * 4 ^ A, hA, by positivity, fun m w hw => ?_⟩
  unfold Lfac
  split_ifs with hm
  · simp only [norm_zero]; positivity
  have := natAbs_four_mul_sqfreePart_ne_zero hm
  refine (hbd _ (chiM m hm) w hw).trans ?_
  have hq : (((4 * sqfreePart m).natAbs : ℕ) : ℝ) ≤ 4 * (1 + |(m : ℝ)|) := by
    have h := natAbs_four_mul_sqfreePart_le m
    have h' : (((4 * sqfreePart m).natAbs : ℕ) : ℝ) ≤ 4 * (m.natAbs : ℝ) := by exact_mod_cast h
    linarith [one_le_natAbs_add (m := m)]
  calc B * ((((4 * sqfreePart m).natAbs : ℕ) : ℝ) * (2 + ‖w‖)) ^ A
      ≤ B * ((4 * (1 + |(m : ℝ)|)) * (2 + ‖w‖)) ^ A := by gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring

theorem polyBd_Zfac (N : ℕ) : PolyBd (Zfac N) :=
  (((polyBd_Gfac N).mul (polyBd_Nfac N)).mul (polyBd_Tfac N)).mul polyBd_Lfac


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
