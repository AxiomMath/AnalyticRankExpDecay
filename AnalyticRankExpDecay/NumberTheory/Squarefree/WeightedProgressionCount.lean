module

public import AnalyticRankExpDecay.Mollifier.Defs
public import AnalyticRankExpDecay.NumberTheory.Squarefree.ProgressionCount

/-!
# Smoothly weighted squarefree counts in a coprime progression

For a `C¹` weight `F` supported in `[A, B] ⊂ (0, ∞)`, uniformly in `Q`, `r` coprime to `Q`, `a` a
unit modulo `Q` and `D ≥ 1`,
`∑_{n squarefree, (n,r)=1, n ≡ a (Q)} F(n/D) = d_Q ∏_{p ∣ r} p/(p+1) · D ∫ F + O(√r √D)`.
The unweighted count has error `≤ 4 √r √N` (sieve by `d² ∣ n` up to `√N` and count each
progression exactly); partial summation against the Lipschitz weight and a Riemann-sum comparison
with `∫ F` give the weighted version.

## Main results

* `squarefree_coprime_count_error`: the unweighted count, with error `4 √r √N`.
* `exists_norm_tsum_squarefree_coprime_sub_le`: the weighted count, with the density
  `coprimeSquarefreeDensity`.
* `exists_norm_tsum_squarefree_progression_sub_le`: the same with `squarefreeProgressionDensity`.
-/

@[expose] public section

noncomputable section

namespace AnalyticRankExpDecay.Squarefree

/-- The elementary coprime progression count with its finite Euler density. -/
theorem coprime_progression_count_error_product (r Q : ℕ) (hr : r ≠ 0) (hQ : 0 < Q)
    (hc : r.Coprime Q) (a : ℤ) (A B : ℝ) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋,
      if r.Coprime n.natAbs ∧ Int.ModEq Q n a then (1 : ℝ) else 0) -
      ((B-A)/Q) * ∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)| ≤ 2*Real.sqrt r := by
  rw [← sum_moebius_divisors_div_eq_prod r hr]
  exact (coprime_progression_count_error r Q hr hQ hc a A B hAB).trans
    (moebius_divisor_mass_le_two_sqrt r)

/-- The real counting version of the exact squarefree progression sieve. -/
theorem squarefree_coprime_count_sieve (N Q r : ℕ) (a : ℤ)
    (ha : a.natAbs.Coprime Q) :
    (∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) =
      ∑ h ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun h => h.Coprime (Q*r)),
        (ArithmeticFunction.moebius h : ℝ) *
          ∑ v ∈ Finset.Icc 1 (N/h^2),
            if r.Coprime v ∧ Int.ModEq Q (v : ℤ) (a*Nat.gcdA (h^2) Q) then (1 : ℝ) else 0 := by
  classical
  rw [sum_squarefree_Icc (fun n => if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) N]
  simp only [zsmul_eq_mul]
  have hzero : ∀ h ∈ Finset.Icc 1 N, ¬ h.Coprime (Q*r) →
      (∑ v ∈ Finset.Icc 1 (N/h^2),
        if r.Coprime (h^2*v) ∧ Int.ModEq Q ((h^2*v : ℕ) : ℤ) a then (1 : ℝ) else 0) = 0 := by
    intro h _ hcop
    apply Finset.sum_eq_zero
    intro v _
    rw [ite_eq_right]
    rintro ⟨hrv, hmod⟩
    have hmod' : Int.ModEq Q ((h : ℤ)^2 * v) a := by exact_mod_cast hmod
    have hQ := square_factor_coprime_of_modEq Q h v a ha hmod'
    have hrh : r.Coprime h := Nat.Coprime.coprime_dvd_right
      ((dvd_pow_self h (by decide : 2 ≠ 0)).trans (dvd_mul_right _ v)) hrv
    exact hcop (Nat.Coprime.mul_right hQ hrh.symm)
  have hinner : ∀ h, h.Coprime (Q*r) →
      (∑ v ∈ Finset.Icc 1 (N/h^2),
        if r.Coprime (h^2*v) ∧ Int.ModEq Q ((h^2*v : ℕ) : ℤ) a then (1 : ℝ) else 0) =
      ∑ v ∈ Finset.Icc 1 (N/h^2),
        if r.Coprime v ∧ Int.ModEq Q (v : ℤ) (a*Nat.gcdA (h^2) Q) then (1 : ℝ) else 0 := by
    intro h hcop
    have hhQ : h.Coprime Q := (Nat.coprime_mul_iff_right.mp hcop).1
    have hhr : r.Coprime h := (Nat.coprime_mul_iff_right.mp hcop).2.symm
    have hb : Int.ModEq Q ((h : ℤ)^2 * Nat.gcdA (h^2) Q) 1 := by
      have := gcdA_modEq_one (h^2) Q (hhQ.pow_left 2)
      exact_mod_cast this
    apply Finset.sum_congr rfl
    intro v _
    have h1 : r.Coprime (h^2*v) ↔ r.Coprime v := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨fun hh => hh.2, fun hh => ⟨hhr.pow_right 2, hh⟩⟩
    have h2 : Int.ModEq Q ((h^2*v : ℕ) : ℤ) a ↔ Int.ModEq Q (v : ℤ) (a*Nat.gcdA (h^2) Q) := by
      push_cast
      exact square_factor_modEq_iff Q h a (Nat.gcdA (h^2) Q) v hb
    simp only [h1, h2]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun h => h.Coprime (Q*r))]
  rw [Finset.sum_eq_zero (s := (Finset.Icc 1 N).filter (fun h => ¬ h.Coprime (Q*r))) (by
    intro h hh
    rw [Finset.mem_filter] at hh
    rw [hzero h hh.1 hh.2, mul_zero]), add_zero]
  rw [Finset.sum_congr rfl (fun h hh => by rw [hinner h (Finset.mem_filter.mp hh).2])]
  symm
  apply Finset.sum_subset
  · intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hh, hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2.trans (Nat.sqrt_le_self N)⟩, hc⟩
  · intro h hh hnot
    have hn : Nat.sqrt N < h := by
      by_contra! hn
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, hn⟩,
        (Finset.mem_filter.mp hh).2⟩)
    have hd : N / h ^ 2 = 0 := Nat.div_eq_of_lt (Nat.sqrt_lt'.mp hn)
    simp [hd]

/-- The floor of a quotient of naturals is their natural quotient, cast to the integers. -/
theorem floor_nat_div (N d : ℕ) (hd : 0 < d) :
    ⌊(N : ℝ)/d⌋ = ((N/d : ℕ) : ℤ) := by
  apply Int.floor_eq_iff.mpr
  constructor
  · simpa only [Int.cast_natCast] using (Nat.cast_div_le (m := N) (n := d) : ((N/d : ℕ) : ℝ) ≤ N/d)
  · rw [div_lt_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    have h := Nat.lt_div_mul_add (a := N) hd
    push_cast
    exact_mod_cast (by simpa [add_mul, one_mul] using h : N < (N/d+1)*d)

/-- The inner progression count at a quotient cutoff has its real-length main term. -/
theorem coprime_progression_quotient_count_error (r Q N d : ℕ) (hr : r ≠ 0)
    (hQ : 0 < Q) (hd : 0 < d) (hc : r.Coprime Q) (a : ℤ) :
    |(∑ n ∈ Finset.Icc 1 (N/d),
      if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) -
      ((N : ℝ)/d/Q) * ∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)| ≤ 2*Real.sqrt r := by
  have h := coprime_progression_count_error_product r Q hr hQ hc a 0 ((N : ℝ)/d)
    (by positivity)
  rw [Int.floor_zero, floor_nat_div N d hd, sub_zero] at h
  have he := sum_nat_Icc_eq_int_Ioc
    (fun n : ℤ => if r.Coprime n.natAbs ∧ Int.ModEq Q n a then (1 : ℝ) else 0) (N/d)
  simp only [Int.natAbs_natCast] at he
  rwa [← he] at h

/-- Before the infinite density limit, the squarefree counting error is bounded by the sieve
length. -/
theorem squarefree_coprime_count_finite_error (N Q r : ℕ) (hr : r ≠ 0)
    (hQ : 0 < Q) (hc : r.Coprime Q) (a : ℤ) (ha : a.natAbs.Coprime Q) :
    |(∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) -
      ((N : ℝ)/Q) * (∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)) *
        ∑ h ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun h => h.Coprime (Q*r)),
          (ArithmeticFunction.moebius h : ℝ)/(h : ℝ)^2| ≤
      2*Real.sqrt r*(Nat.sqrt N : ℝ) := by
  rw [squarefree_coprime_count_sieve N Q r a ha, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ h ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun h => h.Coprime (Q*r)),
        2*Real.sqrt r := by
      apply Finset.sum_le_sum
      intro h hh
      have hh0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
      have he (x : ℝ) : (ArithmeticFunction.moebius h : ℝ)*x -
          ((N : ℝ)/Q)*(∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹))*
            ((ArithmeticFunction.moebius h : ℝ)/(h : ℝ)^2) =
          (ArithmeticFunction.moebius h : ℝ) * (x-
            ((N : ℝ)/(h^2 : ℕ)/Q)*(∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹))) := by
        push_cast
        ring
      rw [he, abs_mul]
      have hmu : |(ArithmeticFunction.moebius h : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := h))
      have herr := coprime_progression_quotient_count_error r Q N (h^2) hr hQ
        (pow_pos hh0 2) hc (a*Nat.gcdA (h^2) Q)
      exact (mul_le_mul hmu herr (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ ≤ ∑ h ∈ Finset.Icc 1 (Nat.sqrt N), 2*Real.sqrt r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro h hh hn
      positivity
    _ = _ := by simp; ring

/-- Finite coprime Möbius sums agree with the standard initial partial sums. -/
theorem coprimeMoebius_finite_real (M H : ℕ) :
    (∑ h ∈ (Finset.Icc 1 H).filter (fun h => h.Coprime M),
      (ArithmeticFunction.moebius h : ℝ)/(h : ℝ)^2) =
      ∑ n ∈ Finset.range (H+1), coprimeMoebiusTerm M n := by
  rw [Finset.sum_filter]
  change (∑ n ∈ Finset.Icc 1 H, coprimeMoebiusTerm M n) = _
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
  simp [coprimeMoebiusTerm_zero]

/-- The local totient product has absolute value at most one. -/
theorem abs_totient_product_le_one (r : ℕ) (hr : r ≠ 0) :
    |∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)| ≤ 1 := by
  rw [← sum_moebius_divisors_div_eq_prod r hr, sum_moebius_divisors_div r hr,
    abs_of_nonneg (by positivity)]
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hr : (0 : ℝ) < r)).mpr
  exact_mod_cast Nat.totient_le r

/-- The infinite squarefree coefficient has precisely the predicted finite local correction. -/
theorem squarefree_coprime_density_coefficient (Q r : ℕ) (hr : r ≠ 0) (hc : Q.Coprime r) :
    (Q : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)) *
      (∑' n : ℕ, coprimeMoebiusTerm (Q*r) n) =
    coprimeSquarefreeDensity Q * ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1)) := by
  rw [mul_assoc, mul_comm (∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)),
    coprimeMoebius_totient_factors Q r hr hc, ← mul_assoc,
    coprimeMoebius_eulerProduct Q]
  rfl

/-- A positive integer divided by its integer square root is at most twice its real square root. -/
theorem div_nat_sqrt_le (N : ℕ) (hN : 0 < N) :
    (N : ℝ)/(Nat.sqrt N : ℝ) ≤ 2*Real.sqrt N := by
  have hH : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hHr : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hH
  have hu := Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt N))
  have hur : (N : ℝ) < ((Nat.sqrt N : ℝ)+1)^2 := by
    exact_mod_cast
      (by simpa only [Nat.succ_eq_add_one, pow_two] using hu : N < (Nat.sqrt N+1)^2)
  have hs := Real.sq_sqrt (Nat.cast_nonneg N)
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  have hroot : Real.sqrt N ≤ 2*(Nat.sqrt N : ℝ) := by nlinarith
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < Nat.sqrt N)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hroot hs0]

/-- The unweighted principal progression average has a uniform square-root error. -/
theorem squarefree_coprime_count_error (N Q r : ℕ) (hr : r ≠ 0)
    (hQ : 0 < Q) (hc : r.Coprime Q) (a : ℤ) (ha : a.natAbs.Coprime Q) :
    |(∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) -
      coprimeSquarefreeDensity Q * N *
        ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1))| ≤
      4*Real.sqrt r*Real.sqrt N := by
  by_cases hN : N = 0
  · simp [hN]
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  have hH : 0 < Nat.sqrt N := by
    have : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    omega
  have hf := squarefree_coprime_count_finite_error N Q r hr hQ hc a ha
  rw [coprimeMoebius_finite_real] at hf
  let P : ℝ := ∏ p ∈ r.primeFactors, (1-(p : ℝ)⁻¹)
  let T : ℝ := ∑ n ∈ Finset.range (Nat.sqrt N+1), coprimeMoebiusTerm (Q*r) n
  let S : ℝ := ∑' n : ℕ, coprimeMoebiusTerm (Q*r) n
  have hmain : coprimeSquarefreeDensity Q * N *
      (∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1))) = ((N : ℝ)/Q)*P*S := by
    have h := squarefree_coprime_density_coefficient Q r hr hc.symm
    dsimp [P, S]
    linear_combination -(N : ℝ)*h
  rw [hmain]
  have htail : |((N : ℝ)/Q)*P*T - ((N : ℝ)/Q)*P*S| ≤ (N : ℝ)/(Nat.sqrt N : ℝ) := by
    have ht : |T-S| ≤ (Nat.sqrt N : ℝ)⁻¹ := by
      have ht := coprimeMoebius_truncation (Q*r) (Nat.sqrt N) hH
      simpa only [Real.norm_eq_abs, abs_sub_comm, T, S] using ht
    have hP : |P| ≤ 1 := abs_totient_product_le_one r hr
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hNQ : (N : ℝ)/Q ≤ N := div_le_self (Nat.cast_nonneg N) hQr
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)/Q)]
    calc
      _ ≤ ((N : ℝ)/Q)*1*(Nat.sqrt N : ℝ)⁻¹ := by gcongr
      _ ≤ (N : ℝ)*1*(Nat.sqrt N : ℝ)⁻¹ := by gcongr
      _ = _ := by ring
  have hsmall : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast Nat.sqrt_le' N
  have hr1 : 1 ≤ Real.sqrt r := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hab := abs_sub_le
    (∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0)
    (((N : ℝ)/Q)*P*T) (((N : ℝ)/Q)*P*S)
  have hb := div_nat_sqrt_le N hNp
  have hprod := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2*Real.sqrt r)
  have hrprod := mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg (N : ℝ))
  dsimp [P, T] at hab htail
  nlinarith

/-- A continuous compactly supported weight has a nonnegative global norm bound. -/
theorem exists_norm_le_of_hasCompactSupport (F : ℝ → ℂ) (hF : Continuous F)
    (hs : HasCompactSupport F) : ∃ U : ℝ, 0 ≤ U ∧ ∀ x, ‖F x‖ ≤ U := by
  obtain ⟨U, hU⟩ := (hs.isCompact_range hF).isBounded.exists_norm_le
  refine ⟨max U 0, le_max_right _ _, fun x => ?_⟩
  exact (hU (F x) (Set.mem_range_self x)).trans (le_max_left _ _)

/-- A continuously differentiable compactly supported weight is globally Lipschitz. -/
theorem compact_weight_lipschitz (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (hs : HasCompactSupport F) : ∃ C : NNReal, LipschitzWith C F := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_of_hasCompactSupport (deriv F)
    (hF.continuous_deriv le_rfl) hs.deriv
  exact ⟨⟨C, hC⟩, lipschitzWith_of_nnNorm_deriv_le
    (hF.differentiable (by norm_num)) (fun x => hb x)⟩

/-- Finite partial summation controls a weight by its size and discrete variation. -/
theorem norm_sum_weighted_le (c w : ℕ → ℂ) (N : ℕ) (B U L : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ j ≤ N, ‖∑ k ∈ Finset.range j, c k‖ ≤ B)
    (hw : ∀ j, ‖w j‖ ≤ U) (hd : ∀ j, ‖w (j + 1) - w j‖ ≤ L) :
    ‖∑ j ∈ Finset.range N, w j * c j‖ ≤ (U+(N : ℝ)*L)*B := by
  have he := Finset.sum_range_by_parts w c N
  simp only [smul_eq_mul] at he
  rw [he]
  apply (norm_sub_le _ _).trans
  have hfirst : ‖w (N-1) * ∑ j ∈ Finset.range N, c j‖ ≤ U*B := by
    rw [norm_mul]
    exact mul_le_mul (hw _) (hc N le_rfl) (norm_nonneg _) (le_trans (norm_nonneg (w 0)) (hw 0))
  have hsum : ‖∑ j ∈ Finset.range (N-1), (w (j+1)-w j) *
      ∑ k ∈ Finset.range (j+1), c k‖ ≤ (N : ℝ)*L*B := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (N-1), L*B := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul (hd j) (hc (j+1) (by have := Finset.mem_range.mp hj; omega))
          (norm_nonneg _) hL
      _ = ((N-1 : ℕ) : ℝ)*(L*B) := by simp
      _ ≤ (N : ℝ)*(L*B) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le N 1) (mul_nonneg hL hB)
      _ = _ := by ring
  nlinarith

/-- Adjacent samples of a Lipschitz weight have total variation proportional to the mesh. -/
theorem lipschitz_sample_difference (F : ℝ → ℂ) (C : NNReal) (hF : LipschitzWith C F)
    (D : ℝ) (hD : 0 < D) (j : ℕ) :
    ‖F (((j+1 : ℕ) : ℝ)/D) - F ((j : ℝ)/D)‖ ≤ (C : ℝ)/D := by
  have he : ((j+1 : ℕ) : ℝ)/D - (j : ℝ)/D = D⁻¹ := by push_cast; ring
  have h := hF.norm_sub_le (((j+1 : ℕ) : ℝ)/D) ((j : ℝ)/D)
  rw [he, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)] at h
  simpa only [div_eq_mul_inv] using h

/-- A sampled Lipschitz weight preserves a uniform partial-sum estimate. -/
theorem norm_sum_sampled_weight_le (c : ℕ → ℂ) (N : ℕ) (B U D : ℝ)
    (hB : 0 ≤ B) (hD : 0 < D) (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) (hU : ∀ x, ‖F x‖ ≤ U)
    (hc : ∀ j ≤ N, ‖∑ k ∈ Finset.range j, c k‖ ≤ B) :
    ‖∑ j ∈ Finset.range N, F (((j+1 : ℕ) : ℝ)/D)*c j‖ ≤
      (U+(N : ℝ)*(C : ℝ)/D)*B := by
  have h := norm_sum_weighted_le c (fun j => F (((j+1 : ℕ) : ℝ)/D)) N B U
    ((C : ℝ)/D) hB (by positivity) hc (fun j => hU _) (fun j =>
      lipschitz_sample_difference F C hF D hD (j+1))
  simpa only [mul_div_assoc] using h

/-- On a unit cell, replacing a Lipschitz function by its right endpoint costs at most its
constant. -/
theorem lipschitz_unit_integral_error (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) (a : ℝ) :
    ‖F (a+1) - ∫ x in a..a+1, F x‖ ≤ C := by
  have he : F (a+1) - ∫ x in a..a+1, F x =
      ∫ x in a..a+1, F (a+1) - F x := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hF.continuous.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a+1) (C := (C : ℝ)) (f := fun x => F (a+1)-F x) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      apply (hF.norm_sub_le _ _).trans
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
      nlinarith [C.coe_nonneg, hx.1])
  simpa using h

/-- Right-endpoint summation on an integer interval has error at most length times Lipschitz
constant. -/
theorem lipschitz_sum_integral_error (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, F (j+1)) - ∫ x in (0 : ℝ)..N, F x‖ ≤
      (N : ℝ)*C := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF.continuous.intervalIntegrable 0 (N : ℝ))
      (hF.continuous.intervalIntegrable (N : ℝ) ((N : ℝ)+1))
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, ← he]
    have hr : (∑ j ∈ Finset.range N, F (j+1)) + F (N+1) -
        ((∫ x in (0 : ℝ)..N, F x) + ∫ x in (N : ℝ)..N+1, F x) =
        ((∑ j ∈ Finset.range N, F (j+1)) - ∫ x in (0 : ℝ)..N, F x) +
          (F (N+1) - ∫ x in (N : ℝ)..N+1, F x) := by ring
    rw [hr]
    exact (norm_add_le _ _).trans (by
      have h := lipschitz_unit_integral_error F C hF N
      nlinarith)

/-- Positive support identifies a sufficiently long interval integral with the full integral. -/
theorem integral_eq_full_of_positive_support (F : ℝ → ℂ) {A B T : ℝ}
    (hA : 0 < A) (hT : 0 ≤ T) (hBT : B ≤ T)
    (hs : Function.support F ⊆ Set.Icc A B) :
    (∫ x in (0 : ℝ)..T, F x) = ∫ x : ℝ, F x := by
  rw [intervalIntegral.integral_of_le hT]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  have h := hs hn
  exact hx ⟨lt_of_lt_of_le hA h.1, h.2.trans hBT⟩

/-- Dilation divides the Lipschitz constant by the positive scale. -/
theorem lipschitz_sampled_function (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) (D : ℝ) (hD : 0 < D) :
    LipschitzWith (⟨(C : ℝ)/D, by positivity⟩ : NNReal) (fun x : ℝ => F (x/D)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (F (x/D)) (F (y/D)) ≤ (C : ℝ)*dist (x/D) (y/D) := hF.dist_le_mul _ _
    _ = ((C : ℝ)/D)*dist x y := by
      simp only [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hD]
      ring

/-- A finite sampled sum differs from the correspondingly dilated interval integral by its mesh
error. -/
theorem sampled_sum_integral_error (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) (N : ℕ) (D : ℝ) (hD : 0 < D) :
    ‖(∑ j ∈ Finset.range N, F (((j+1 : ℕ) : ℝ)/D)) -
      (D : ℂ)*(∫ x in (0 : ℝ)..(N : ℝ)/D, F x)‖ ≤ (N : ℝ)*C/D := by
  have h := lipschitz_sum_integral_error (fun x => F (x/D))
    ⟨(C : ℝ)/D, by positivity⟩ (lipschitz_sampled_function F C hF D hD) N
  change ‖(∑ j ∈ Finset.range N, F (((j : ℝ)+1)/D)) -
    ∫ x in (0 : ℝ)..N, F (x/D)‖ ≤ (N : ℝ)*((C : ℝ)/D) at h
  rw [intervalIntegral.integral_comp_div F hD.ne'] at h
  simpa only [Nat.cast_add, Nat.cast_one, zero_div, Complex.real_smul,
    NNReal.coe_mk, mul_div_assoc] using h

/-- A compactly supported sampled sum has a uniform integral-comparison error for scales at
least one. -/
theorem compact_sampled_sum_integral_error (F : ℝ → ℂ) (C : NNReal)
    (hF : LipschitzWith C F) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hs : Function.support F ⊆ Set.Icc A B) (D : ℝ) (hD : 1 ≤ D) :
    ‖(∑ j ∈ Finset.range (⌊B*D⌋₊+1), F (((j+1 : ℕ) : ℝ)/D)) -
      (D : ℂ)*(∫ x : ℝ, F x)‖ ≤ (B+1)*C := by
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hBT : B ≤ ((⌊B*D⌋₊+1 : ℕ) : ℝ)/D := by
    apply (le_div_iff₀ hDp).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (B*D)).le
  have h := sampled_sum_integral_error F C hF (⌊B*D⌋₊+1) D hDp
  rw [integral_eq_full_of_positive_support F hA (by positivity) hBT hs] at h
  apply h.trans
  have hn := Nat.floor_le (mul_nonneg hB hDp.le)
  apply (div_le_iff₀ hDp).mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hn C.coe_nonneg,
    mul_le_mul_of_nonneg_right hD C.coe_nonneg]

/-- Positive compact support gives an exact finite range for any sampled coefficient sequence. -/
theorem compact_weighted_tsum_eq_range (c : ℕ → ℂ) (F : ℝ → ℂ)
    {A B D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hs : Function.support F ⊆ Set.Icc A B) (N : ℕ) (hN : B * D ≤ N) :
    (∑' n : ℕ, c n * F ((n : ℝ)/D)) =
      ∑ j ∈ Finset.range N, c (j+1) * F (((j+1 : ℕ) : ℝ)/D) := by
  rw [← sum_nat_Icc_eq_range (fun n => c n * F ((n : ℝ)/D)) N]
  apply tsum_eq_sum
  intro n hn
  have hz : F ((n : ℝ)/D) = 0 := by
    by_contra hf
    have h := hs hf
    apply hn
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra h0
      have hn0 : n = 0 := by omega
      simp only [hn0, Nat.cast_zero, zero_div] at h
      linarith [h.1]
    · have hnB : (n : ℝ) ≤ B*D := (div_le_iff₀ hD).mp h.2
      exact_mod_cast hnB.trans hN
  rw [hz, mul_zero]

/-- The principal density coefficient is uniformly bounded, including its local corrections. -/
theorem squarefree_coprime_density_norm_le (Q r : ℕ) (hQ : 0 < Q)
    (hr : r ≠ 0) (hc : r.Coprime Q) :
    |coprimeSquarefreeDensity Q *
      ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1))| ≤ 2 := by
  rw [← squarefree_coprime_density_coefficient Q r hr hc.symm, abs_mul, abs_mul]
  have hS : |∑' n : ℕ, coprimeMoebiusTerm (Q*r) n| ≤ 2 := by
    have ht := coprimeMoebius_truncation (Q*r) 1 (by omega)
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      coprimeMoebiusTerm_zero, coprimeMoebiusTerm_one, zero_add, Real.norm_eq_abs, Nat.cast_one,
      inv_one] at ht
    have := abs_add_le ((∑' n : ℕ, coprimeMoebiusTerm (Q*r) n)-1) 1
    norm_num at this
    linarith
  have hI : |(Q : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hQ)
  have hP := abs_totient_product_le_one r hr
  have h := mul_le_mul (mul_le_mul hI hP (abs_nonneg _) (by norm_num)) hS
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1*1)
  simpa only [one_mul] using h

/-- Partial summation of the centered squarefree count, before comparison with an integral. -/
theorem squarefree_coprime_weighted_centered (N Q r : ℕ) (hr : r ≠ 0)
    (hQ : 0 < Q) (hc : r.Coprime Q) (a : ℤ) (ha : a.natAbs.Coprime Q)
    (F : ℝ → ℂ) (C : NNReal) (hF : LipschitzWith C F) (U D : ℝ)
    (hU : ∀ x, ‖F x‖ ≤ U) (hD : 0 < D) :
    ‖(∑ j ∈ Finset.range N,
        if Squarefree (j+1) ∧ r.Coprime (j+1) ∧ Int.ModEq Q ((j+1 : ℕ) : ℤ) a
        then F (((j+1 : ℕ) : ℝ)/D) else 0) -
      ((coprimeSquarefreeDensity Q *
        ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range N, F (((j+1 : ℕ) : ℝ)/D)‖ ≤
      (U+(N : ℝ)*C/D)*(4*Real.sqrt r*Real.sqrt N) := by
  classical
  let δ : ℝ := coprimeSquarefreeDensity Q *
    ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1))
  let b : ℕ → ℝ := fun j =>
    if Squarefree (j+1) ∧ r.Coprime (j+1) ∧ Int.ModEq Q ((j+1 : ℕ) : ℤ) a then 1 else 0
  let c : ℕ → ℂ := fun j => ((b j-δ : ℝ) : ℂ)
  have he (J : ℕ) : (∑ j ∈ Finset.range J, b j) =
      ∑ n ∈ (Finset.Icc 1 J).filter Squarefree,
        if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter, sum_nat_Icc_eq_range]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [b, ite_and]
  have hp (J : ℕ) (hJ : J ≤ N) : ‖∑ j ∈ Finset.range J, c j‖ ≤
      4*Real.sqrt r*Real.sqrt N := by
    have ht := squarefree_coprime_count_error J Q r hr hQ hc a ha
    have hce : (∑ j ∈ Finset.range J, c j) =
        (((∑ j ∈ Finset.range J, b j) - δ*J : ℝ) : ℂ) := by
      simp [c, Finset.sum_sub_distrib, mul_comm]
    rw [hce, Complex.norm_real, Real.norm_eq_abs, he]
    have ht' : |(∑ n ∈ (Finset.Icc 1 J).filter Squarefree,
        if r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then (1 : ℝ) else 0) - δ*J| ≤
        4*Real.sqrt r*Real.sqrt J := by
      simpa only [δ, mul_assoc, mul_comm, mul_left_comm] using ht
    exact ht'.trans (by gcongr)
  have h := norm_sum_sampled_weight_le c N (4*Real.sqrt r*Real.sqrt N)
    U D (by positivity) hD F C hF hU hp
  convert h using 2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [c, b, δ]
  split_ifs <;> push_cast <;> ring

/-- The smooth principal squarefree count has its full integral main term and a uniform error. -/
theorem exists_norm_tsum_squarefree_coprime_sub_le (F : ℝ → ℂ)
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hs : Function.support F ⊆ Set.Icc A B) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q r : ℕ, 0 < Q → r ≠ 0 → r.Coprime Q →
      ∀ a : ℤ, a.natAbs.Coprime Q → ∀ D : ℝ, 1 ≤ D →
      ‖(∑' n : ℕ, if Squarefree n ∧ r.Coprime n ∧ Int.ModEq Q (n : ℤ) a
          then F ((n : ℝ)/D) else 0) -
        ((coprimeSquarefreeDensity Q *
          ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1)) : ℝ) : ℂ) *
          (D : ℂ) * (∫ x : ℝ, F x)‖ ≤ K*Real.sqrt r*Real.sqrt D := by
  classical
  obtain ⟨U, hU, hu⟩ := exists_norm_le_of_hasCompactSupport F hF.continuous hsupp
  obtain ⟨C, hC⟩ := compact_weight_lipschitz F hF hsupp
  let V : ℝ := U+(B+1)*C
  let K : ℝ := 4*V*Real.sqrt (B+1) + 2*(B+1)*C + 1
  refine ⟨K, by dsimp [K, V]; positivity, ?_⟩
  intro Q r hQ hr hc a ha D hD
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let N : ℕ := ⌊B*D⌋₊+1
  let δ : ℂ := ((coprimeSquarefreeDensity Q *
    ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1)) : ℝ) : ℂ)
  let T : ℂ := ∑ j ∈ Finset.range N, F (((j+1 : ℕ) : ℝ)/D)
  let S : ℂ := ∑ j ∈ Finset.range N,
    if Squarefree (j+1) ∧ r.Coprime (j+1) ∧ Int.ModEq Q ((j+1 : ℕ) : ℤ) a
      then F (((j+1 : ℕ) : ℝ)/D) else 0
  have hnlo : B*D ≤ (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (B*D)).le
  have hnhi : (N : ℝ) ≤ (B+1)*D := by
    have hn := Nat.floor_le (mul_nonneg hB hDp.le)
    dsimp [N]
    push_cast
    nlinarith
  have he : (∑' n : ℕ, if Squarefree n ∧ r.Coprime n ∧ Int.ModEq Q (n : ℤ) a
      then F ((n : ℝ)/D) else 0) = S := by
    have h := compact_weighted_tsum_eq_range
      (fun n => if Squarefree n ∧ r.Coprime n ∧ Int.ModEq Q (n : ℤ) a then 1 else 0)
      F hA hDp hs N hnlo
    simpa only [ite_mul, one_mul, zero_mul, S] using h
  rw [he]
  change ‖S-δ*D*(∫ x : ℝ, F x)‖ ≤ _
  have hcenter : ‖S-δ*T‖ ≤ (U+(N : ℝ)*C/D)*(4*Real.sqrt r*Real.sqrt N) :=
    squarefree_coprime_weighted_centered N Q r hr hQ hc a ha F C hC U D hu hDp
  have hriem : ‖T-(D : ℂ)*(∫ x : ℝ, F x)‖ ≤ (B+1)*C :=
    compact_sampled_sum_integral_error F C hC hA hB hs D hD
  have hδ : ‖δ‖ ≤ 2 := by
    simpa only [δ, Complex.norm_real, Real.norm_eq_abs] using
      squarefree_coprime_density_norm_le Q r hQ hr hc
  have hV : U+(N : ℝ)*C/D ≤ V := by
    apply add_le_add_right
    apply (div_le_iff₀ hDp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hnhi C.coe_nonneg]
  have hroot : Real.sqrt N ≤ Real.sqrt (B+1)*Real.sqrt D := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ B+1)]
    exact Real.sqrt_le_sqrt hnhi
  have hr1 : 1 ≤ Real.sqrt r := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hD1 : 1 ≤ Real.sqrt D := by
    apply (Real.le_sqrt (by norm_num) hDp.le).mpr
    simpa using hD
  have herr : ‖δ*(T-(D : ℂ)*(∫ x : ℝ, F x))‖ ≤ 2*((B+1)*C) := by
    rw [norm_mul]
    exact mul_le_mul hδ hriem (norm_nonneg _) (by norm_num)
  have hsplit : S-δ*D*(∫ x : ℝ, F x) =
      (S-δ*T) + δ*(T-(D : ℂ)*(∫ x : ℝ, F x)) := by ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply (add_le_add hcenter herr).trans
  calc
    _ ≤ V*(4*Real.sqrt r*(Real.sqrt (B+1)*Real.sqrt D)) + 2*((B+1)*C) := by
      gcongr
    _ ≤ K*Real.sqrt r*Real.sqrt D := by
      have hp : 1 ≤ Real.sqrt r*Real.sqrt D := one_le_mul_of_one_le_of_one_le hr1 hD1
      have hnon : 0 ≤ 2*((B+1)*C) := by positivity
      have hm := mul_le_mul_of_nonneg_left hp hnon
      dsimp [K]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (Real.sqrt_nonneg D)]

/-- `coprimeSquarefreeDensity` agrees with `squarefreeProgressionDensity`. -/
theorem coprimeSquarefreeDensity_eq (Q : ℕ) :
    coprimeSquarefreeDensity Q = AnalyticRankExpDecay.squarefreeProgressionDensity Q := by
  classical
  unfold coprimeSquarefreeDensity AnalyticRankExpDecay.squarefreeProgressionDensity
  congr 1
  have h1 := tprod_subtype ({p : ℕ | p.Prime})
    (fun p : ℕ => if p ∣ Q then (1 : ℝ) else 1 - (p : ℝ)⁻¹ ^ 2)
  have h2 := tprod_subtype ({p : ℕ | p.Prime ∧ ¬ p ∣ Q}) (fun p : ℕ => (1 - ((p : ℝ) ^ 2)⁻¹))
  refine (h1.trans ?_).trans h2.symm
  congr 1
  funext n
  by_cases hn : n.Prime
  · by_cases hd : n ∣ Q
    · simp [Set.mulIndicator, hn, hd]
    · simp [Set.mulIndicator, hn, hd, inv_pow]
  · simp [Set.mulIndicator, hn]

/-- The smooth principal squarefree count in a coprime progression, with the density
`squarefreeProgressionDensity`. -/
theorem exists_norm_tsum_squarefree_progression_sub_le (F : ℝ → ℂ)
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hs : Function.support F ⊆ Set.Icc A B) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q r : ℕ, 0 < Q → r ≠ 0 → r.Coprime Q →
      ∀ a : ℤ, a.natAbs.Coprime Q → ∀ D : ℝ, 1 ≤ D →
      ‖(∑' n : ℕ, if Squarefree n ∧ r.Coprime n ∧ Int.ModEq Q (n : ℤ) a
          then F ((n : ℝ)/D) else 0) -
        ((AnalyticRankExpDecay.squarefreeProgressionDensity Q *
          ∏ p ∈ r.primeFactors, ((p : ℝ)/(p+1)) : ℝ) : ℂ) *
          (D : ℂ) * (∫ x : ℝ, F x)‖ ≤ K*Real.sqrt r*Real.sqrt D := by
  simp only [← coprimeSquarefreeDensity_eq]
  exact exists_norm_tsum_squarefree_coprime_sub_le F hF hsupp hA hB hs


end AnalyticRankExpDecay.Squarefree

end

end
