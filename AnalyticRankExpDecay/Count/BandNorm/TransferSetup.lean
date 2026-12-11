module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Arithmetic lemmas for the homogeneous transfer

Elementary arithmetic facts used in the transfer of the band norm from the prime model to the actual
family: the divisor bound `d₄ ≤ d₆`, the crude bound `|λ_f(n)| ≤ n` from the Ramanujan–Petersson
bound, an eventual comparison `B L^A ≤ e^{c L^θ}`, and the fact that the auxiliary polynomials
`B_i` are supported on integers coprime to the bad product of `f`. The last statement goes through
the property "every prime factor lies outside `S`", which is stable under the literal
convolutions, powers and Taylor truncations that build `auxiliaryPolynomial`.

## Main results

* `divisorFunction_four_le_six`: `d₄(n) ≤ d₆(n)`.
* `abs_normalizedHeckeCoeff_le`: `|λ_f(n)| ≤ n`.
* `exists_mul_rpow_le_exp`: `B L^A ≤ e^{c L^θ}` for large `L`.
* `auxiliaryPolynomial_support_coprime`: the support of `B_i` consists of `n ≠ 0` coprime to the
  bad product of `f`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology

/-! ### Divisor and coefficient bounds -/

/-- Appending two factors `1` injects `4`-factorizations into `6`-factorizations. -/
theorem divisorFunction_four_le_six (n : ℕ) : divisorFunction 4 n ≤ divisorFunction 6 n := by
  unfold divisorFunction
  split_ifs with hn
  · exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let e : (Fin 4 → ℕ) → (Fin 6 → ℕ) := fun a i =>
      if h : (i : ℕ) < 4 then a ⟨i, h⟩ else 1
    refine Finset.card_le_card_of_injOn e ?_ ?_
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, Finset.mem_Icc] at ha ⊢
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨fun i => ?_, ?_⟩
      · simp only [e]
        split_ifs with h
        · exact ha1 _
        · exact ⟨le_rfl, hn1⟩
      · rw [← ha2, Fin.prod_univ_six, Fin.prod_univ_four]
        simp [e]
    · intro a _ b _ hab
      funext i
      have := congrFun hab ⟨i, by omega⟩
      simpa [e] using this

private theorem norm_sum_pow_mul_pow_le (α β : ℂ) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (a : ℕ) :
    ‖∑ j ∈ Finset.range (a + 1), α ^ j * β ^ (a - j)‖ ≤ a + 1 := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (a + 1), ‖α ^ j * β ^ (a - j)‖
      ≤ ∑ _j ∈ Finset.range (a + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow, norm_pow]
        exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hα) (pow_le_one₀ (norm_nonneg _) hβ)
          (by positivity) zero_le_one).trans_eq (one_mul 1)
    _ = a + 1 := by simp

/-- The Ramanujan–Petersson bound gives the crude bound `|λ_f(n)| ≤ n`. -/
theorem abs_normalizedHeckeCoeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (n : ℕ) :
    |normalizedHeckeCoeff f n| ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff]
  rw [normalizedHeckeCoeff_eq_prod_primeFactors f hn, Finset.abs_prod]
  have hfac : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) = n := by
    rw [← Nat.cast_prod]
    congr 1
    have hprim : ∀ p ∈ (n.factorization).support, Nat.Prime p := fun p hp =>
      (Nat.mem_primeFactors.mp (by simpa [Nat.support_factorization] using hp)).1
    have h := (Nat.eq_factorization_iff hn.ne' hprim).mp rfl
    simpa [Finsupp.prod, Nat.support_factorization] using h
  rw [← hfac]
  apply Finset.prod_le_prod₀
  · intro _ _; exact abs_nonneg _
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 := normalizedHeckeCoeff_prime_pow f hpp (n.factorization p)
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hpp
  have h2 := norm_sum_pow_mul_pow_le _ _ hα hβ (n.factorization p)
  rw [← h1, Complex.norm_real, Real.norm_eq_abs] at h2
  refine h2.trans ?_
  push_cast
  have h3 : ((n.factorization p : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (n.factorization p) := by
    have := Nat.lt_two_pow_self (n := n.factorization p)
    exact_mod_cast this
  refine h3.trans (pow_le_pow_left₀ (by norm_num) ?_ _)
  exact_mod_cast hpp.two_le

/-- Powers of `L` lose against `exp (c L^θ)`. -/
theorem exists_mul_rpow_le_exp (A B c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → B * L ^ A ≤ Real.exp (c * L ^ θ) := by
  have hg : Tendsto (fun x : ℝ => x ^ (A / θ) / Real.exp (c * x)) atTop (𝓝 0) :=
    (isLittleO_rpow_exp_pos_mul_atTop (A / θ) hc).tendsto_div_nhds_zero
  have h1 : Tendsto (fun L : ℝ => (L ^ θ) ^ (A / θ) / Real.exp (c * L ^ θ)) atTop (𝓝 0) :=
    hg.comp (tendsto_rpow_atTop hθ)
  have h2 : ∀ᶠ L : ℝ in atTop, (L ^ θ) ^ (A / θ) / Real.exp (c * L ^ θ) ≤ 1 / (|B| + 1) :=
    h1.eventually (ge_mem_nhds (by positivity))
  have h3 : ∀ᶠ L : ℝ in atTop, (0 : ℝ) ≤ L := eventually_ge_atTop 0
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (h2.and h3)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hL1, hL0⟩ := hL₀ L hL
  rw [← Real.rpow_mul hL0, mul_div_cancel₀ _ hθ.ne', div_le_iff₀ (Real.exp_pos _)] at hL1
  have hLA : 0 ≤ L ^ A := Real.rpow_nonneg hL0 _
  have hB : B ≤ |B| + 1 := by linarith [le_abs_self B]
  calc B * L ^ A ≤ (|B| + 1) * L ^ A := mul_le_mul_of_nonneg_right hB hLA
    _ ≤ (|B| + 1) * (1 / (|B| + 1) * Real.exp (c * L ^ θ)) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = Real.exp (c * L ^ θ) := by field_simp

/-! ### Supports away from the bad primes -/

/-- `n` is nonzero and has no prime factor in `S`. -/
private def IsGoodIndex (S : Finset ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ∉ S

/-- Every index in the support is good. -/
private def HasGoodSupport (S : Finset ℕ) (A : ℕ →₀ ℂ) : Prop := ∀ n ∈ A.support, IsGoodIndex S n

private theorem IsGoodIndex.mul {S : Finset ℕ} {m n : ℕ} (hm : IsGoodIndex S m)
    (hn : IsGoodIndex S n) :
    IsGoodIndex S (m * n) := by
  refine ⟨mul_ne_zero hm.1 hn.1, fun p hp hpd => ?_⟩
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact hm.2 p hp h
  · exact hn.2 p hp h

private theorem hasGoodSupport_dirichletConvolution {S : Finset ℕ} {A B : ℕ →₀ ℂ}
    (hA : HasGoodSupport S A)
    (hB : HasGoodSupport S B) : HasGoodSupport S (dirichletConvolution A B) := by
  intro n hn
  unfold dirichletConvolution at hn
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp (Finsupp.support_onFinset_subset hn)
  exact IsGoodIndex.mul (hA a ha) (hB b hb)

private theorem hasGoodSupport_zero (S : Finset ℕ) : HasGoodSupport S 0 := by
  intro n hn; simp at hn

private theorem hasGoodSupport_single_one (S : Finset ℕ) : HasGoodSupport S
    (Finsupp.single 1 1) := by
  intro n hn
  have : n = 1 := by
    have := Finsupp.support_single_subset hn
    simpa using this
  subst this
  exact ⟨one_ne_zero, fun p hp hpd => absurd (Nat.le_of_dvd one_pos hpd) (by
    have := hp.two_le; omega)⟩

private theorem hasGoodSupport_single {S : Finset ℕ} (n : ℕ) (c : ℂ) (h : IsGoodIndex S n ∨ c = 0) :
    HasGoodSupport S (Finsupp.single n c) := by
  rcases h with h | h
  · intro m hm
    have : m = n := by
      have := Finsupp.support_single_subset hm
      simpa using this
    rw [this]; exact h
  · rw [h, Finsupp.single_zero]; exact hasGoodSupport_zero S

private theorem HasGoodSupport.add {S : Finset ℕ} {A B : ℕ →₀ ℂ} (hA : HasGoodSupport S A)
    (hB : HasGoodSupport S B) : HasGoodSupport S (A + B) := by
  intro n hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
  · exact hA n h
  · exact hB n h

private theorem HasGoodSupport.smul {S : Finset ℕ} {A : ℕ →₀ ℂ} (c : ℂ) (hA : HasGoodSupport S A) :
    HasGoodSupport S (c • A) := by
  intro n hn
  exact hA n (Finsupp.support_smul hn)

private theorem hasGoodSupport_sum {S : Finset ℕ} {ι : Type*} (s : Finset ι) (F : ι → ℕ →₀ ℂ)
    (hF : ∀ i ∈ s, HasGoodSupport S (F i)) : HasGoodSupport S (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGoodSupport_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HasGoodSupport.add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem hasGoodSupport_literalPower {S : Finset ℕ} {A : ℕ →₀ ℂ}
    (hA : HasGoodSupport S A) (a : ℕ) :
    HasGoodSupport S (literalPower A a) := by
  induction a with
  | zero => exact hasGoodSupport_single_one S
  | succ a ih => exact hasGoodSupport_dirichletConvolution ih hA

private theorem hasGoodSupport_literalTaylor {S : Finset ℕ} {A : ℕ →₀ ℂ}
    (hA : HasGoodSupport S A) (k : ℕ) :
    HasGoodSupport S (literalTaylor k A) := by
  unfold literalTaylor
  exact hasGoodSupport_sum _ _ fun a _ => HasGoodSupport.smul _ (hasGoodSupport_literalPower hA a)

private theorem isGoodIndex_prime {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    IsGoodIndex S p := by
  refine ⟨hp.ne_zero, fun q hq hqd => ?_⟩
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqd]; exact hpS

private theorem isGoodIndex_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (k : ℕ) :
    IsGoodIndex S (p ^ k) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, fun q hq hqd => ?_⟩
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)]; exact hpS

open scoped Classical in
private theorem hasGoodSupport_smallReciprocal (f : HolomorphicNewform) (S : Finset ℕ) (sigma y : ℝ)
    (ny : ℕ) : HasGoodSupport S (smallReciprocal f S sigma y ny) := by
  unfold smallReciprocal
  refine hasGoodSupport_sum _ _ fun n hn => hasGoodSupport_single _ _ ?_
  rw [Finset.mem_filter] at hn
  by_cases h0 : n = 0
  · right
    subst h0
    simp [reciprocalCoeff]
  · left
    exact ⟨h0, fun p hp hpd => (hn.2.1 p hp hpd).1⟩

open scoped Classical in
private theorem hasGoodSupport_blockPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y lower upper : ℝ) : HasGoodSupport S (blockPolynomial f S sigma y lower upper) := by
  unfold blockPolynomial
  refine hasGoodSupport_sum _ _ fun p hp => hasGoodSupport_single _ _ (Or.inl ?_)
  rw [Finset.mem_filter] at hp
  exact isGoodIndex_prime hp.2.1 hp.2.2.1

open scoped Classical in
private theorem hasGoodSupport_constantAtUnit_correctionPolynomial (f : HolomorphicNewform)
    (S : Finset ℕ)
    (sigma y z : ℝ) :
    HasGoodSupport S (constantAtUnit (correctionPolynomial f S sigma y z)) := by
  unfold constantAtUnit
  set A := correctionPolynomial f S sigma y z with hA
  have hrest : HasGoodSupport S (∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
      (Finsupp.single (p ^ 2)
          (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma)) : ℝ)) : ℂ) +
        Finsupp.single (p ^ 3)
          (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * sigma)) : ℝ)) : ℂ))) := by
    refine hasGoodSupport_sum _ _ fun p hp => ?_
    rw [Finset.mem_filter] at hp
    exact HasGoodSupport.add (hasGoodSupport_single _ _
        (Or.inl (isGoodIndex_prime_pow hp.2.1 hp.2.2.1 2)))
      (hasGoodSupport_single _ _ (Or.inl (isGoodIndex_prime_pow hp.2.1 hp.2.2.1 3)))
  refine HasGoodSupport.add ?_ ?_
  · exact hasGoodSupport_single _ _ (Or.inl ⟨one_ne_zero, fun p hp hpd => absurd
      (Nat.le_of_dvd one_pos hpd) (by have := hp.two_le; omega)⟩)
  · intro n hn
    rw [Finsupp.support_erase, Finset.mem_erase] at hn
    obtain ⟨hn0, hn⟩ := hn
    rw [hA, correctionPolynomial] at hn
    rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
    · exact absurd (by simpa using Finsupp.support_single_subset h) hn0
    · exact hrest n h

private theorem hasGoodSupport_dirichletConvolutionProd (S : Finset ℕ) (R : ℕ) (F : ℕ → ℕ →₀ ℂ)
    (hF : ∀ s, HasGoodSupport S (F s)) : HasGoodSupport S (dirichletConvolutionProd R F) := by
  unfold dirichletConvolutionProd
  suffices h : ∀ (l : List ℕ) (acc : ℕ →₀ ℂ), HasGoodSupport S acc →
      HasGoodSupport S (l.foldl (fun acc s => dirichletConvolution acc (F s)) acc) from
    h _ _ (hasGoodSupport_single_one S)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (hasGoodSupport_dirichletConvolution h (hF a))

private theorem hasGoodSupport_auxiliaryPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ)
    (D : ℝ) (J j i : ℕ) : HasGoodSupport S (auxiliaryPolynomial f S eta D J j i) := by
  unfold auxiliaryPolynomial retainedBlockTaylorProduct
  refine HasGoodSupport.smul _
      (hasGoodSupport_dirichletConvolution (hasGoodSupport_dirichletConvolution
    (hasGoodSupport_smallReciprocal _ _ _ _ _)
    (hasGoodSupport_literalTaylor (hasGoodSupport_constantAtUnit_correctionPolynomial _ _ _ _ _) _))
    (hasGoodSupport_dirichletConvolutionProd _ _ _ fun s => hasGoodSupport_literalTaylor
      (HasGoodSupport.smul _ (hasGoodSupport_blockPolynomial _ _ _ _ _ _)) _))

/-- The auxiliary polynomial `B_i` is supported on integers `n ≠ 0` coprime to the bad product
of `f`. -/
theorem auxiliaryPolynomial_support_coprime (f : HolomorphicNewform) (eta : ℕ → ℂ)
    (D : ℝ) (J j i : ℕ) :
    ∀ n ∈ (auxiliaryPolynomial f (badPrimes f) eta D J j i).support,
      n ≠ 0 ∧ Nat.Coprime n (badProduct f) := by
  intro n hn
  have hg := hasGoodSupport_auxiliaryPolynomial f (badPrimes f) eta D J j i n hn
  refine ⟨hg.1, ?_⟩
  unfold badProduct
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hp' : p ∈ (2 * level f).primeFactors := hp
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp').1
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd => ?_)
  exact hg.2 p hpp hd hp

end AnalyticRankExpDecay

end
