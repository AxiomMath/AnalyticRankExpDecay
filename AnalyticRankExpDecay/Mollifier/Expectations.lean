module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Analysis.Mellin.Decay
import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import Mathlib.Tactic.Lemma

/-!
# Prime expectations of multiplicative states and Mellin decay of numerator weights

Three ingredients of the finite-mollifier mean square. First, enlarging the prime set `𝒫` does not
change the expectation of a function of the coordinates in `𝒫 ∪ S`. Second, the integer-law
expectation of a multiplicative state: for odd `n` whose prime factors lie in `𝒫` and outside the
fixed set `S`, `𝔼_int ξ(n) = 𝟙_{n = □} ∏_{p ∣ n} (1 - 1/p)`; the expectation of a monomial
`∏ ξ(p)^{e_p}` factors into its fixed values and the independent local moments `𝔼 ξ(p)^e`, which
vanish for odd `e`. Third, the Mellin transform of a numerator weight `H` supported in `[1/2, 2N]`
decays like `𝓜₁₂(H) L (1 + |y|)^{-12}` on the line `Re s = 1/L`, by twelve integrations by parts
in the logarithmic variable.

## Main results

* `finitePrimeExpectation_eq_of_subset`: enlarging the prime set does not change the expectation
  of a function of the coordinates in `𝒫 ∪ S`.
* `sum_primeStateLaw_mul_sub_one_pow`: the local moment `𝔼 (ξ(p) - 1)^e` of the prime state law.
* `integerPrimeExpectation_multiplicativeState`: the integer-law expectation of `ξ ↦ ξ(n)`.
* `mellinTransform_numerator_decay`: `|𝔐H(1/L + iy)| ≪ 𝓜₁₂(H) L (1 + |y|)^{-12}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The local moment of the prime state law: `𝔼 (ξ(p) - 1)^e` is `1` for `e = 0`, `1 - ν(p)` for
even `e > 0` and `0` for odd `e`. -/
lemma sum_primeStateLaw_mul_sub_one_pow (ν : ℕ → ℝ) (p e : ℕ) :
    (∑ i : Fin 3, (primeStateLaw ν p i : ℂ) * (((i : ℕ) : ℂ) - 1) ^ e) =
      if e = 0 then 1 else if Even e then (1 - (ν p : ℂ)) else 0 := by
  by_cases he : e = 0
  · subst e
    simp [primeStateLaw, Fin.sum_univ_succ]
    ring
  · simp only [ite_eq_right he]
    simp only [primeStateLaw, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_sub, Matrix.cons_val_succ,
      Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zero_pow he, mul_zero,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, Fin.val_eq_zero, zero_add,
      one_pow, mul_one, Finset.sum_const, Finset.card_singleton, one_smul]
    split_ifs with h
    · rw [h.neg_one_pow]
      ring
    · have ho : Odd e := Nat.not_even_iff_odd.mp h
      rw [ho.neg_one_pow]
      ring

/-- Independent local moments multiply, explicitly as a finite sum over assignments. -/
lemma sum_prod_primeStateLaw_mul_pow (ν : ℕ → ℝ) (P : Finset ℕ) (e : ℕ → ℕ) :
    (∑ ξ : ↥P → Fin 3,
      (∏ p : ↥P, (primeStateLaw ν p (ξ p) : ℂ)) *
        ∏ p : ↥P, (((ξ p : ℕ) : ℂ) - 1) ^ (e p)) =
      ∏ p : P, if e p = 0 then 1 else if Even (e p) then (1 - (ν p : ℂ)) else 0 := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : P) (i : Fin 3) =>
    (primeStateLaw ν p i : ℂ) * (((i : ℕ) : ℂ) - 1) ^ (e p))]
  simp_rw [sum_primeStateLaw_mul_sub_one_pow]

/-- A monomial expectation is the product of its fixed values and its independent local moments. -/
lemma finitePrimeExpectation_prod_pow (ν : ℕ → ℝ) (S P : Finset ℕ)
    (η : ℕ → ℂ) (e : ℕ → ℕ) :
    finitePrimeExpectation ν S η P (fun ξ => ∏ p ∈ P, ξ p ^ e p) =
      (∏ p ∈ P ∩ S, η p ^ e p) *
        ∏ p ∈ P \ S, if e p = 0 then 1 else if Even (e p) then (1 - (ν p : ℂ)) else 0 := by
  classical
  have he (ξ : ↥(P \ S) → Fin 3) :
      (∏ p ∈ P, finitePrimeExtension S η P ξ p ^ e p) =
        (∏ p ∈ P ∩ S, η p ^ e p) *
          ∏ p : ↥(P \ S), (((ξ p : ℕ) : ℂ) - 1) ^ e p := by
    rw [← Finset.prod_inter_mul_prod_sdiff P S (fun p => finitePrimeExtension S η P ξ p ^ e p)]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have hpS : p ∈ S := (Finset.mem_inter.mp hp).2
      have hns : p ∉ P \ S := by
        rintro hn
        exact (Finset.mem_sdiff.mp hn).2 hpS
      simp [finitePrimeExtension, hpS, hns]
    · rw [← Finset.prod_coe_sort (P \ S) (fun p => finitePrimeExtension S η P ξ p ^ e p)]
      apply Finset.prod_congr rfl
      intro p hp
      simp [finitePrimeExtension]
  change (∑ ξ : ↥(P \ S) → Fin 3,
    (∏ p ∈ P, finitePrimeExtension S η P ξ p ^ e p) *
      ∏ p : ↥(P \ S), (primeStateLaw ν p (ξ p) : ℂ)) = _
  simp_rw [he]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have hm := sum_prod_primeStateLaw_mul_pow ν (P \ S) e
  rw [Finset.prod_coe_sort (P \ S) (fun p =>
    if e p = 0 then (1 : ℂ) else if Even (e p) then (1 - (ν p : ℂ)) else 0)] at hm
  convert hm using 1
  apply Finset.sum_congr rfl
  intro ξ hξ
  ring

/-- For odd `n` supported outside `S`, `𝔼_int ξ(n) = 𝟙_{n = □} ∏_{p ∣ n} (1 - 1/p)`, where the
expectation is taken over a finite prime set `𝒫` containing the prime divisors of `n`. -/
theorem integerPrimeExpectation_multiplicativeState (S P : Finset ℕ) (eta : ℕ → ℂ) (n : ℕ)
    (hn : Odd n) (hS : ∀ p ∈ n.primeFactors, p ∉ S) (hP : ∀ p ∈ n.primeFactors, p ∈ P) :
    integerPrimeExpectation S P eta (fun ξ => multiplicativeState ξ n) =
      if IsSquare n then ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℂ)) else 0 := by
  classical
  have hodd0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have hfac_zero (p : ℕ) (hpn : p ∉ n.primeFactors) : n.factorization p = 0 := by
    by_contra h0
    apply hpn
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr h0
  have hfac_ne_zero (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
    have hs_ : p ∈ n.factorization.support := by
      simpa [Nat.support_factorization] using hp
    exact Finsupp.mem_support_iff.mp hs_
  have hmono (ξ : ℕ → ℂ) : multiplicativeState ξ n = ∏ p ∈ P, ξ p ^ n.factorization p := by
    rw [multiplicativeState_eq_prod]
    refine Finset.prod_subset (fun p hp => hP p hp) ?_
    intro p hp hpn
    rw [hfac_zero p hpn]
    simp
  unfold integerPrimeExpectation
  simp_rw [hmono]
  rw [finitePrimeExpectation_prod_pow (fun p => 1 / (p : ℝ)) S P eta n.factorization]
  have hPS : (∏ p ∈ P ∩ S, eta p ^ n.factorization p) = 1 := by
    refine Finset.prod_eq_one ?_
    intro p hp
    have hpS : p ∈ S := (Finset.mem_inter.mp hp).2
    have hpn : p ∉ n.primeFactors := by
      intro hpp
      exact hS p hpp hpS
    rw [hfac_zero p hpn]
    simp
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) :
      (if n.factorization p = 0 then (1 : ℂ) else if Even (n.factorization p) then
          (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0) =
        if Even (n.factorization p) then (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0 := by
    have hf : n.factorization p ≠ 0 := hfac_ne_zero p hp
    by_cases hev : Even (n.factorization p) <;> simp [hf, hev]
  have hsec : (∏ p ∈ P \ S, if n.factorization p = 0 then (1 : ℂ)
        else if Even (n.factorization p) then (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0) =
      ∏ p ∈ n.primeFactors, if Even (n.factorization p) then
        (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0 := by
    have hpf_sub : n.primeFactors ⊆ P \ S := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨hP p hp, hS p hp⟩
    have hsub : (∏ p ∈ P \ S, if n.factorization p = 0 then (1 : ℂ) else
          if Even (n.factorization p) then (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0) =
        ∏ p ∈ n.primeFactors, if n.factorization p = 0 then (1 : ℂ) else
          if Even (n.factorization p) then (1 - ((1 / (p : ℝ) : ℝ) : ℂ)) else 0 := by
      symm
      refine Finset.prod_subset (fun p hp => hpf_sub hp) ?_
      intro p hp hpn
      rw [hfac_zero p hpn]
      simp
    rw [hsub]
    refine Finset.prod_congr rfl ?_
    intro p hp
    exact hF p hp
  rw [hPS, hsec, one_mul]
  by_cases hs : IsSquare n
  · rw [ite_eq_left hs]
    obtain ⟨r, hr⟩ := hs
    have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
      rw [hr, ← sq, Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    apply Finset.prod_congr rfl
    intro p hp
    have hev : Even (n.factorization p) := he p hp
    simp [ite_eq_left hev]
  · rw [ite_eq_right hs]
    obtain ⟨p, hp, he⟩ := exists_odd_factorization_of_not_isSquare hodd0 hs
    exact Finset.prod_eq_zero hp (by
      have hodd : Odd (n.factorization p) := he
      simp [Nat.not_even_iff_odd.mpr hodd])

/-- Let `D ≥ e^16`, `L = log D`, `1 ≤ N ≤ D²`, and `y ∈ ℝ`. If `H : ℝ → ℂ` is smooth, supported in
`[1/2, 2N]`, and has finite `𝓜₁₂(H)`, then `|𝔐H(1/L + iy)| ≪ 𝓜₁₂(H) L (1 + |y|)^{-12}`, with an
absolute implied constant. -/
theorem mellinTransform_numerator_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (D N y : ℝ) (H : ℝ → ℂ), Real.exp 16 ≤ D → 1 ≤ N → N ≤ D ^ 2 →
      ContDiff ℝ (⊤ : ℕ∞) H → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H x = 0) →
      BddAbove {a : ℝ | ∃ m : ℕ, m ≤ 12 ∧ ∃ x : ℝ, 0 < x ∧
        a = ‖(logarithmicDerivative^[m] H) x‖} →
        ‖mellinTransform H (((1 / Real.log D : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * numeratorSeminorm H * Real.log D * (1 + |y|) ^ (-12 : ℤ) := by
  refine ⟨(2 : ℝ) ^ (27 : ℕ) * Real.exp 3, by positivity, ?_⟩
  intro D N y H hD hN hND hH hsupp hbdd
  have hL : 16 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 16) hD
    simpa using h
  have hL0 : 0 < Real.log D := by linarith
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hlogN : Real.log (2 * N) ≤ 3 * Real.log D := by
    have hh := Real.log_le_log hN0 hND
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hwidth : Real.log (2 * N) - Real.log (1 / 2 : ℝ) ≤ 4 * Real.log D := by
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : tsupport H ⊆ Set.Icc (1 / 2) (2 * N) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    exact hx (hsupp x h)
  have hM : ∀ m ≤ 12, ∀ x : ℝ, 0 < x →
      ‖((logarithmicDerivative^[m]) H) x‖ ≤ numeratorSeminorm H :=
    fun m hm x hx => le_csSup hbdd ⟨m, hm, x, hx, rfl⟩
  have hM0 : 0 ≤ numeratorSeminorm H := (norm_nonneg _).trans (hM 0 (by omega) 1 one_pos)
  have hc1 : 1 / Real.log D ≤ 1 := (div_le_one hL0).mpr (by linarith)
  have hB : 1 / Real.log D * Real.log (2 * N) ≤ 3 := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hL0).mpr (by linarith)
  have hint : ∀ n ≤ 12, (∫ u : ℝ,
      ‖iteratedDeriv n (Mellin.weightedLogProfile H (1 / Real.log D)) u‖) ≤
        4 * Real.log D * ((2 : ℝ) ^ (12 : ℕ) * numeratorSeminorm H * Real.exp 3) := by
    intro n hn
    apply (Mellin.integral_norm_iteratedDeriv_weightedLogProfile_le hH hs
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 2 * N) hM
      (by positivity) hc1 hB hn).trans
    apply mul_le_mul hwidth
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hM0
    · positivity
    · positivity
  rw [Mellin.mellinTransform_eq_fourierTransform]
  have hb := Mellin.fourierTransform_norm_le_of_compact
    (Mellin.weightedLogProfile_contDiff hH (1 / Real.log D))
    (Mellin.weightedLogProfile_hasCompactSupport hs (by norm_num) _) 12 (-y)
  rw [abs_neg] at hb
  have h0 := hint 0 (by omega)
  have h12 := hint 12 le_rfl
  simp only [iteratedDeriv_zero] at h0
  rw [zpow_neg, zpow_ofNat]
  refine hb.trans ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2 ^ (12 : ℕ) * (2 * (4 * Real.log D *
        ((2 : ℝ) ^ (12 : ℕ) * numeratorSeminorm H * Real.exp 3))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

/-! ### Enlarging the prime set -/

/-- **Extension of the finite-prime expectation**. If `A`
depends
only on the coordinates in the finite prime set `𝒫 ∪ S` and `𝒫 ⊆ 𝒫'`, then
`𝔼_{ν,S,η;𝒫'} A = 𝔼_{ν,S,η;𝒫} A`. -/
theorem finitePrimeExpectation_eq_of_subset (nu : ℕ → ℝ) (S P P' : Finset ℕ) (eta : ℕ → ℂ)
    (A : (ℕ → ℂ) → ℂ) (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P ∪ S, ξ p = ξ' p) → A ξ = A ξ')
    (hP : P ⊆ P') :
    finitePrimeExpectation nu S eta P' A = finitePrimeExpectation nu S eta P A := by
  classical
  have hT : P \ S ⊆ P' \ S := Finset.sdiff_subset_sdiff hP le_rfl
  -- restriction of an assignment on `P' \ S` to `P \ S`
  let res : ((P' \ S : Finset ℕ) → Fin 3) → ((P \ S : Finset ℕ) → Fin 3) :=
    fun s t => s ⟨t.1, hT t.2⟩
  have hAext : ∀ s : (P' \ S : Finset ℕ) → Fin 3,
      A (finitePrimeExtension S eta P' s) = A (finitePrimeExtension S eta P (res s)) := by
    intro s
    apply hA
    intro p hp
    unfold finitePrimeExtension
    by_cases hpS : p ∈ S
    · have h1 : p ∉ P' \ S := fun h => (Finset.mem_sdiff.mp h).2 hpS
      have h2 : p ∉ P \ S := fun h => (Finset.mem_sdiff.mp h).2 hpS
      rw [dite_eq_right h1, dite_eq_right h2]
    · have hpP : p ∈ P := by
        rcases Finset.mem_union.mp hp with h | h
        · exact h
        · exact absurd h hpS
      have h2 : p ∈ P \ S := Finset.mem_sdiff.mpr ⟨hpP, hpS⟩
      rw [dite_eq_left (hT h2), dite_eq_left h2]
  have hsum1 : ∀ q : ℕ, ∑ i : Fin 3, ((primeStateLaw nu q i : ℝ) : ℂ) = 1 := by
    intro q
    rw [Fin.sum_univ_three]
    simp only [primeStateLaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  let pr : (P' \ S : Finset ℕ) → Prop := fun a => (a : ℕ) ∈ P \ S
  let e1 : {a : (P' \ S : Finset ℕ) // pr a} ≃ (P \ S : Finset ℕ) :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun t => ⟨⟨t.1, hT t.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let μ : ℕ → Fin 3 → ℂ := fun q i => ((primeStateLaw nu q i : ℝ) : ℂ)
  let e := Equiv.piEquivPiSubtypeProd pr (fun _ => Fin 3)
  unfold finitePrimeExpectation
  calc ∑ s : (P' \ S : Finset ℕ) → Fin 3,
        A (finitePrimeExtension S eta P' s) * ∏ p : (P' \ S : Finset ℕ), μ p (s p)
      = ∑ s : (P' \ S : Finset ℕ) → Fin 3,
          A (finitePrimeExtension S eta P (res s)) *
            ((∏ a : {a // pr a}, μ a (s a)) * ∏ a : {a // ¬ pr a}, μ a (s a)) := by
        refine Fintype.sum_congr _ _ fun s => ?_
        rw [hAext s, Fintype.prod_subtype_mul_prod_subtype pr (fun p => μ p (s p))]
    _ = ∑ x : ((a : {a // pr a}) → Fin 3) × ((a : {a // ¬ pr a}) → Fin 3),
          A (finitePrimeExtension S eta P (fun t => x.1 (e1.symm t))) *
            ((∏ a : {a // pr a}, μ a (x.1 a)) * ∏ a : {a // ¬ pr a}, μ a (x.2 a)) := by
        refine Fintype.sum_equiv e _ _ fun s => ?_
        rfl
    _ = ∑ x1 : (a : {a // pr a}) → Fin 3,
          A (finitePrimeExtension S eta P (fun t => x1 (e1.symm t))) *
            (∏ a : {a // pr a}, μ a (x1 a)) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun x1 => ?_
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (a : {a // ¬ pr a}) (i : Fin 3) => μ a i)]
        simp only [μ, hsum1, Finset.prod_const_one, mul_one]
    _ = ∑ s : (P \ S : Finset ℕ) → Fin 3,
          A (finitePrimeExtension S eta P s) * ∏ p : (P \ S : Finset ℕ), μ p (s p) := by
        refine Fintype.sum_equiv (Equiv.arrowCongr e1 (Equiv.refl _)) _ _ fun x1 => ?_
        have h1 : (fun t => x1 (e1.symm t)) = (Equiv.arrowCongr e1 (Equiv.refl _)) x1 := rfl
        rw [h1]
        congr 1
        exact Fintype.prod_equiv e1 _ _ fun a => rfl

end AnalyticRankExpDecay

end
