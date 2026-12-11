module

public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Lemma

/-!
# Divisor-function estimates

Bounds for the divisor functions `d_h(n)` (`divisorFunction`, the number of ordered `h`-tuples in
`{1, …, n}` with product `n`). The machinery is developed for the equivalent encoding
`divisorFunctionT` by tuples of `Fin n` values plus one, for which the recursion
`d_{h+1}(n) = ∑_{d ∣ n} d_h(n / d)` is cleanest: `d_h` is submultiplicative in `n`,
`d_a(n) d_b(n) ≤ d_{ab}(n)`, and the weighted divisor sums satisfy, by the hyperbola method and an
integral comparison, `∑_{n ≤ Y} d_h(n) n^{-1/2} ≤ 2 √Y (1 + log Y)^{h-1}`.

## Main definitions

* `divisorFunctionT`: the divisor count in the `Fin n`-encoding.

## Main results

* `divisorFunctionT_eq_zeta_pow`, `divisorFunction_eq_T`: `d_h = ζ^h` and the two encodings agree.
* `sum_divisorT_inv_sqrt_le`: the half-power divisor sum estimate.
* `divisorFunction_mul_le`: `d_a(n) d_b(n) ≤ d_{ab}(n)` for positive `a, b, n`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped BigOperators

/-! ### Ordered factorization counts -/

/-- The divisor count in the `Fin n`-encoding: `v i + 1 ∈ {1, …, n}`. -/
def divisorFunctionT (h n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin h → Fin n)).filter
    (fun v => (∏ i : Fin h, ((v i : ℕ) + 1)) = n)).card

private lemma divisorFunctionT_zero (h : ℕ) : divisorFunctionT h 0 = 0 := by
  classical
  rw [divisorFunctionT]
  have hfilter : (Finset.univ : Finset (Fin h → Fin 0)).filter
      (fun v => (∏ i : Fin h, ((v i : ℕ) + 1)) = 0) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hprod
      have hp : 0 < ∏ i : Fin h, ((v i : ℕ) + 1) :=
        Finset.prod_pos (fun _ _ => Nat.succ_pos _)
      omega
    · intro hv
      simp at hv
  rw [hfilter]
  simp

private lemma divisorFunctionT_order_zero (n : ℕ) :
    divisorFunctionT 0 n = if n = 1 then 1 else 0 := by
  classical
  by_cases hn : n = 1
  · subst n
    simp [divisorFunctionT]
  · simp [divisorFunctionT, hn, eq_comm]

private lemma divisorFunctionT_one (h : ℕ) : divisorFunctionT h 1 = 1 := by
  classical
  unfold divisorFunctionT
  have hfilter : (Finset.univ : Finset (Fin h → Fin 1)).filter
      (fun v => (∏ i : Fin h, ((v i : ℕ) + 1)) = 1) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    apply Finset.prod_eq_one
    intro i hi
    have hvi : (v i : ℕ) < 1 := (v i).isLt
    omega
  rw [hfilter]
  simp

private lemma divisorFunctionT_order_one {n : ℕ} (hn : 0 < n) : divisorFunctionT 1 n = 1 := by
  classical
  unfold divisorFunctionT
  let v : Fin 1 → Fin n := fun _ => ⟨n - 1, by omega⟩
  have he : ((Finset.univ : Finset (Fin 1 → Fin n)).filter
      (fun w => (∏ i : Fin 1, ((w i : ℕ) + 1)) = n)) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_one,
      Finset.mem_singleton]
    constructor
    · intro hw
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Fin.ext
      dsimp [v]
      omega
    · rintro rfl
      dsimp [v]
      omega
  rw [he]
  simp

private lemma tuple_entry_lt_product {h N : ℕ} (v : Fin h → Fin N) (i : Fin h) :
    (v i : ℕ) < ∏ j : Fin h, ((v j : ℕ) + 1) := by
  have hp : 0 < ∏ j : Fin h, ((v j : ℕ) + 1) :=
    Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hd := Finset.dvd_prod_of_mem (fun j : Fin h => (v j : ℕ) + 1) (Finset.mem_univ i)
  have := Nat.le_of_dvd hp hd
  omega

/-- Enlarging the coordinate box does not change a fixed product fibre. -/
private lemma divisorFunctionT_ambient_count (h n N : ℕ) (hN : n ≤ N) :
    divisorFunctionT h n =
      ((Finset.univ : Finset (Fin h → Fin N)).filter
        (fun v => (∏ i : Fin h, ((v i : ℕ) + 1)) = n)).card := by
  classical
  let e : {v : Fin h → Fin n // (∏ i : Fin h, ((v i : ℕ) + 1)) = n} ≃
      {v : Fin h → Fin N // (∏ i : Fin h, ((v i : ℕ) + 1)) = n} :=
    { toFun := fun v => ⟨fun i => ⟨v.1 i, (v.1 i).isLt.trans_le hN⟩, v.2⟩
      invFun := fun v => ⟨fun i => ⟨v.1 i, by
        have := tuple_entry_lt_product v.1 i
        simpa only [v.2] using this⟩, v.2⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  simpa only [Fintype.card_subtype, divisorFunctionT] using Fintype.card_congr e

/-- The defining count can equally be written as a finite indicator sum. -/
private lemma divisorFunctionT_indicator_sum (h n : ℕ) :
    divisorFunctionT h n =
      ∑ v : Fin h → Fin n, if (∏ i : Fin h, ((v i : ℕ) + 1)) = n then 1 else 0 := by
  classical
  simp [divisorFunctionT]

/-- Splitting off the first factor gives the exact divisor recursion. -/
private lemma divisorFunctionT_succ (h n : ℕ) :
    divisorFunctionT (h + 1) n = ∑ d ∈ n.divisors, divisorFunctionT h (n / d) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [divisorFunctionT]
  have hsplit :
      divisorFunctionT (h + 1) n =
        ∑ i : Fin n, if (i : ℕ) + 1 ∣ n then divisorFunctionT h (n / ((i : ℕ) + 1)) else 0 := by
    rw [divisorFunctionT_indicator_sum]
    calc
      _ = ∑ w : Fin n × (Fin h → Fin n),
          if ((w.1 : ℕ) + 1) * (∏ i : Fin h, ((w.2 i : ℕ) + 1)) = n then 1 else 0 := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (h + 1) => Fin n)).symm
        intro v
        simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
        rfl
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hd : (i : ℕ) + 1 ∣ n
        · rw [ite_eq_left hd]
          have he (v : Fin h → Fin n) :
              ((i : ℕ) + 1) * (∏ j : Fin h, ((v j : ℕ) + 1)) = n ↔
                (∏ j : Fin h, ((v j : ℕ) + 1)) = n / ((i : ℕ) + 1) := by
            have hmul := Nat.mul_div_cancel' hd
            constructor
            · intro hv
              nlinarith
            · intro hv
              rw [hv]
              exact hmul
          simp_rw [he]
          rw [divisorFunctionT_ambient_count h _ n (Nat.div_le_self _ _)]
          simp
        · rw [ite_eq_right hd]
          apply Finset.sum_eq_zero
          intro v hv
          have he : ¬((i : ℕ) + 1) * (∏ j : Fin h, ((v j : ℕ) + 1)) = n :=
            fun he => hd ⟨_, he.symm⟩
          simp [he]
  rw [hsplit]
  have hdiv : (Finset.Icc 1 n).filter (fun d : ℕ => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hdiv⟩
      exact ⟨hdiv, hn⟩
    · rintro ⟨hdiv, hne⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdiv hnpos
      have hdn : d ≤ n := Nat.le_of_dvd hnpos hdiv
      exact ⟨⟨hd1, hdn⟩, hdiv⟩
  calc
    _ = ∑ d ∈ Finset.Icc 1 n, if d ∣ n then divisorFunctionT h (n / d) else 0 := by
      apply Finset.sum_bij (fun (i : Fin n) _ => (i : ℕ) + 1)
      · intro i hi
        simp only [Finset.mem_Icc]
        omega
      · intro i hi j hj he
        apply Fin.ext
        omega
      · intro d hd
        obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
        refine ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only
        omega
      · intro i hi
        rfl
    _ = ∑ d ∈ n.divisors, divisorFunctionT h (n / d) := by
      rw [← Finset.sum_filter, hdiv]

lemma divisorFunctionT_eq_zeta_pow (h n : ℕ) :
    divisorFunctionT h n = (ArithmeticFunction.zeta ^ h) n := by
  induction h generalizing n with
  | zero =>
      simp [divisorFunctionT_order_zero, ArithmeticFunction.one_apply]
  | succ h ih =>
      rw [divisorFunctionT_succ, pow_succ', ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.zeta d *
          (ArithmeticFunction.zeta ^ h) e)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply, ite_eq_right (Nat.pos_of_mem_divisors hd).ne', one_mul]
      exact ih (n / d)

/-- Ordered factorization counts convolve by adding their degrees. -/
private lemma divisorFunctionT_add (h k n : ℕ) :
    divisorFunctionT (h + k) n =
      ∑ d ∈ n.divisors, divisorFunctionT h d * divisorFunctionT k (n / d) := by
  simp_rw [divisorFunctionT_eq_zeta_pow]
  rw [pow_add, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d e =>
      (ArithmeticFunction.zeta ^ h) d * (ArithmeticFunction.zeta ^ k) e)]

/-- A positive ordered factorization of a product can be refined coordinatewise. -/
private lemma positive_tuple_product_refinement {h a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (v : Fin h → ℕ) (hv : ∀ i, 0 < v i) (hp : (∏ i, v i) = a * b) :
    ∃ x y : Fin h → ℕ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      (∏ i, x i) = a ∧ (∏ i, y i) = b ∧ ∀ i, x i * y i = v i := by
  induction h generalizing a b with
  | zero =>
      have hab : a * b = 1 := by simpa using hp.symm
      have he : a = 1 ∧ b = 1 := by constructor <;> nlinarith
      refine ⟨v, v, hv, hv, ?_, ?_, ?_⟩
      · simpa using he.1.symm
      · simpa using he.2.symm
      · intro i; exact Fin.elim0 i
  | succ h ih =>
      have hdiv : v 0 ∣ a * b := by
        rw [← hp, Fin.prod_univ_succ]
        exact dvd_mul_right _ _
      obtain ⟨a₀, b₀, had, hbd, he⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
      obtain ⟨a', rfl⟩ := had
      obtain ⟨b', rfl⟩ := hbd
      have ha₀ : 0 < a₀ := Nat.pos_of_mul_pos_right ha
      have hb₀ : 0 < b₀ := Nat.pos_of_mul_pos_right hb
      have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
      have hb' : 0 < b' := Nat.pos_of_mul_pos_left hb
      have htail : (∏ i : Fin h, v i.succ) = a' * b' := by
        apply Nat.mul_left_cancel (hv 0)
        calc
          v 0 * (∏ i : Fin h, v i.succ) = (a₀ * a') * (b₀ * b') := by
            simpa only [Fin.prod_univ_succ] using hp
          _ = v 0 * (a' * b') := by rw [he]; ring
      obtain ⟨x, y, hx, hy, hxp, hyp, hxy⟩ :=
        ih ha' hb' (fun i => v i.succ) (fun i => hv i.succ) htail
      refine ⟨Fin.cons a₀ x, Fin.cons b₀ y, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ha₀ (fun j => ?_) i; exact hx j
      · intro i; refine Fin.cases hb₀ (fun j => ?_) i; exact hy j
      · simp [Fin.prod_univ_succ, hxp]
      · simp [Fin.prod_univ_succ, hyp]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using he.symm
        · simpa using hxy j

/-- A positive entry cannot exceed the product of all entries. -/
private lemma positive_tuple_entry_le {h : ℕ} (v : Fin h → ℕ) (hv : ∀ i, 0 < v i)
    (i : Fin h) : v i ≤ ∏ j, v j := by
  exact Nat.le_of_dvd (Finset.prod_pos (fun j _ => hv j))
    (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

/-- The divisor count is submultiplicative in its integer argument. -/
private lemma divisorFunctionT_submultiplicative (h a b : ℕ) :
    divisorFunctionT h (a * b) ≤ divisorFunctionT h a * divisorFunctionT h b := by
  classical
  by_cases ha : a = 0
  · simp [ha, divisorFunctionT_zero]
  by_cases hb : b = 0
  · simp [hb, divisorFunctionT_zero]
  have hap : 0 < a := Nat.pos_of_ne_zero ha
  have hbp : 0 < b := Nat.pos_of_ne_zero hb
  let T (n : ℕ) := {v : Fin h → Fin n // (∏ i, ((v i : ℕ) + 1)) = n}
  let f : T a × T b → T (a * b) := fun w =>
    ⟨fun i => ⟨((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) - 1, by
      have hx := (w.1.1 i).isLt
      have hy := (w.2.1 i).isLt
      have hle : ((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) ≤ a * b :=
        Nat.mul_le_mul (by omega) (by omega)
      have hpos : 0 < ((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) := by positivity
      omega⟩, by
      have he (i : Fin h) :
          ((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) - 1 + 1 =
            ((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) := by
        have : 0 < ((w.1.1 i : ℕ) + 1) * ((w.2.1 i : ℕ) + 1) := by positivity
        omega
      simp only [he, Finset.prod_mul_distrib, w.1.2, w.2.2]⟩
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨x, y, hx, hy, hxp, hyp, hxy⟩ := positive_tuple_product_refinement hap hbp
      (fun i => (v.1 i : ℕ) + 1) (fun _ => Nat.succ_pos _) v.2
    have hxa (i : Fin h) : x i ≤ a := by
      simpa only [hxp] using positive_tuple_entry_le x hx i
    have hyb (i : Fin h) : y i ≤ b := by
      simpa only [hyp] using positive_tuple_entry_le y hy i
    let u : T a := ⟨fun i => ⟨x i - 1, by have := hx i; have := hxa i; omega⟩, by
      simpa only [Nat.sub_add_cancel (hx _)] using hxp⟩
    let w : T b := ⟨fun i => ⟨y i - 1, by have := hy i; have := hyb i; omega⟩, by
      simpa only [Nat.sub_add_cancel (hy _)] using hyp⟩
    refine ⟨(u, w), ?_⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    change ((x i - 1 + 1) * (y i - 1 + 1) - 1) = (v.1 i : ℕ)
    rw [Nat.sub_add_cancel (hx i), Nat.sub_add_cancel (hy i), hxy i]
    omega
  have hc := Fintype.card_le_of_surjective f hsurj
  simpa only [T, Fintype.card_prod, Fintype.card_subtype, divisorFunctionT] using hc

/-- Pointwise products of ordered-factorization counts are bounded by multiplied degrees. -/
private lemma divisorFunctionT_product_le (a b n : ℕ) :
    divisorFunctionT a n * divisorFunctionT b n ≤ divisorFunctionT (a * b) n := by
  induction b generalizing n with
  | zero =>
      by_cases hn : n = 1
      · simp [hn, divisorFunctionT_one]
      · simp [divisorFunctionT_order_zero, hn]
  | succ b ih =>
      rw [divisorFunctionT_succ, Finset.mul_sum, Nat.mul_succ, add_comm (a * b) a,
        divisorFunctionT_add]
      apply Finset.sum_le_sum
      intro d hd
      have he : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hsub : divisorFunctionT a n ≤ divisorFunctionT a d * divisorFunctionT a (n / d) := by
        simpa only [he] using divisorFunctionT_submultiplicative a d (n / d)
      calc
        _ ≤ (divisorFunctionT a d * divisorFunctionT a (n / d)) * divisorFunctionT b (n / d) :=
          Nat.mul_le_mul_right _ hsub
        _ = divisorFunctionT a d * (divisorFunctionT a (n / d) * divisorFunctionT b (n / d)) := by
          ring
        _ ≤ _ := Nat.mul_le_mul_left _ (ih (n / d))

/-- The two encodings of the divisor count agree. -/
lemma divisorFunction_eq_T (h n : ℕ) : divisorFunction h n = divisorFunctionT h n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [divisorFunction, divisorFunctionT_zero]
  · have hn0 : n ≠ 0 := hn
    let s1 : Finset (Fin h → ℕ) :=
      (Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 n)).filter
        (fun a : Fin h → ℕ => (∏ i : Fin h, a i) = n)
    let s2 : Finset (Fin h → Fin n) :=
      (Finset.univ : Finset (Fin h → Fin n)).filter
        (fun v => (∏ i : Fin h, ((v i : ℕ) + 1)) = n)
    have hcard : s1.card = s2.card := by
      apply Finset.card_bij (fun (a : Fin h → ℕ) (_ : a ∈ s1) =>
          fun j : Fin h => ⟨a j - 1, by
            have hapi : a ∈ Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 n) :=
              (Finset.mem_filter.mp ‹a ∈ s1›).1
            have haj : a j ∈ Finset.Icc 1 n := (Fintype.mem_piFinset.mp hapi) j
            have hle : a j ≤ n := (Finset.mem_Icc.mp haj).2
            omega⟩)
      · intro a ha
        have hpos (i : Fin h) : 1 ≤ a i :=
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) i)).1
        have hprod : (∏ i : Fin h, ((a i - 1) + 1)) = n := by
          calc
            (∏ i : Fin h, ((a i - 1) + 1)) = ∏ i : Fin h, a i := by
              apply Finset.prod_congr rfl
              intro i hi
              exact Nat.sub_add_cancel (hpos i)
            _ = n := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        funext j
        have hj : (a₁ j - 1) + 1 = (a₂ j - 1) + 1 := by
          simpa using congrArg (fun F : Fin h → Fin n => (F j : ℕ) + 1) heq
        have h1 : 1 ≤ a₁ j :=
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha₁).1) j)).1
        have h2 : 1 ≤ a₂ j :=
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha₂).1) j)).1
        have h₁' : a₁ j = (a₁ j - 1) + 1 := (Nat.sub_add_cancel h1).symm
        have h₂' : a₂ j = (a₂ j - 1) + 1 := (Nat.sub_add_cancel h2).symm
        exact h₁'.trans (hj.trans h₂'.symm)
      · intro v hv
        refine ⟨fun j : Fin h => ((v j : ℕ) + 1), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro j
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact (Finset.mem_filter.mp hv).2
        · funext j
          apply Fin.ext
          change ((v j : ℕ) + 1) - 1 = (v j : ℕ)
          omega
    have h1 : divisorFunction h n = s1.card := by
      simp [divisorFunction, hn0, s1]
    have h2 : divisorFunctionT h n = s2.card := by
      simp [divisorFunctionT, s2]
    rw [h1, h2, hcard]

/-- `Ioc 0 N = Icc 1 N` for the natural numbers. -/
private lemma Ioc_zero_eq_Icc_one (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- The harmonic sum on a positive integer interval is bounded by a logarithm. -/
private lemma sum_Ioc_inv_le_log (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹) ≤ 1 + Real.log N := by
  rw [Ioc_zero_eq_Icc_one]
  have he : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [he]
  exact harmonic_le_one_add_log N

/-- Integral comparison for a nonpositive power above the summability threshold. -/
private lemma sum_Ioc_rpow_le (N : ℕ) {t : ℝ} (ht : -1 < t) (ht0 : t ≤ 0) :
    (∑ n ∈ Finset.Ioc 0 N, (n : ℝ)^t) ≤ (N : ℝ)^(t + 1) / (t + 1) := by
  by_cases hN : N = 0
  · subst N
    simp [Real.zero_rpow (by linarith : t + 1 ≠ 0)]
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have ht1 : 0 < t + 1 := by linarith
  have hant : AntitoneOn (fun x : ℝ => x^t) (Set.Icc (1 : ℝ) N) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy ht0
  have hcmp := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x^t) hN1 (by simpa using hant)
  rw [integral_rpow (Or.inl ht), Nat.cast_one, Real.one_rpow] at hcmp
  have he : (∑ n ∈ Finset.Ioc 0 N, (n : ℝ)^t) =
      1 + ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ)^t := by
    rw [Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ)^t) 1 N 1]
    rw [Ioc_zero_eq_Icc_one, ← Finset.sum_erase_add _ _ (by simp [hN1] : 1 ∈ Finset.Icc 1 N)]
    simp only [Nat.cast_one, Real.one_rpow]
    rw [add_comm]
    congr 1
    congr 1
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [he]
  apply (add_le_add (le_refl 1) hcmp).trans
  apply (le_div_iff₀ ht1).mpr
  field_simp
  nlinarith

/-- Scaling a power sum by an outer divisor produces a harmonic weight. -/
private lemma rpow_mul_div_rpow (x d t : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    d^t * (x / d)^(t + 1) = x^(t + 1) * d⁻¹ := by
  rw [Real.div_rpow hx hd.le, Real.rpow_add hd, Real.rpow_one]
  have hn := (Real.rpow_pos_of_pos hd t).ne'
  field_simp

/-- The weighted divisor majorant obeys the exact convolution identity. -/
private lemma weighted_divisor_convolutionT (h k n : ℕ) (t : ℝ) :
    (∑ d ∈ n.divisors, ((divisorFunctionT h d : ℝ) * (d : ℝ)^t) *
      ((divisorFunctionT k (n / d) : ℝ) * ((n / d : ℕ) : ℝ)^t)) =
      (divisorFunctionT (h + k) n : ℝ) * (n : ℝ)^t := by
  rw [divisorFunctionT_add, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have he : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [Nat.cast_mul]
  calc
    _ = ((divisorFunctionT h d : ℝ) * (divisorFunctionT k (n / d) : ℝ)) *
        ((d : ℝ)^t * ((n / d : ℕ) : ℝ)^t) := by ring
    _ = _ := by rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), he]

/-- Divisor counts with a real power weight, as an arithmetic function. -/
private noncomputable def weightedDivisorFunctionT (h : ℕ) (t : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (divisorFunctionT h n : ℝ) * (n : ℝ)^t, by simp [divisorFunctionT_zero]⟩

@[simp] private theorem weightedDivisorFunctionT_apply (h n : ℕ) (t : ℝ) :
    weightedDivisorFunctionT h t n = (divisorFunctionT h n : ℝ) * (n : ℝ)^t := rfl

/-- Power weighting preserves the degree-addition convolution law. -/
private lemma weightedDivisorFunctionT_add (h k : ℕ) (t : ℝ) :
    weightedDivisorFunctionT (h + k) t =
      weightedDivisorFunctionT h t * weightedDivisorFunctionT k t := by
  ext n
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d e => weightedDivisorFunctionT h t d * weightedDivisorFunctionT k t e)]
  exact (weighted_divisor_convolutionT h k n t).symm

/-- Hyperbola decomposition of the weighted divisor sum. -/
private lemma sum_weightedDivisorFunctionT_succ (h N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.Ioc 0 N, (divisorFunctionT (h + 1) n : ℝ) * (n : ℝ)^t) =
      ∑ d ∈ Finset.Ioc 0 N, (d : ℝ)^t *
        ∑ m ∈ Finset.Ioc 0 (N / d), (divisorFunctionT h m : ℝ) * (m : ℝ)^t := by
  have he := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (weightedDivisorFunctionT 1 t) (weightedDivisorFunctionT h t) N
  rw [← weightedDivisorFunctionT_add, Nat.add_comm 1 h] at he
  simp only [weightedDivisorFunctionT_apply] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  rw [divisorFunctionT_order_one (Finset.mem_Ioc.mp hd).1, Nat.cast_one, one_mul]

/-- Elementary weighted divisor bound, with its degree dependence explicit. -/
private lemma sum_divisorT_rpow_le (h N : ℕ) {t : ℝ} (ht : -1 < t) (ht0 : t ≤ 0) :
    (∑ n ∈ Finset.Ioc 0 N, (divisorFunctionT (h + 1) n : ℝ) * (n : ℝ)^t) ≤
      ((N : ℝ)^(t + 1) / (t + 1)) * (1 + Real.log N)^h := by
  have ht1 : 0 < t + 1 := by linarith
  induction h generalizing N with
  | zero =>
      simp only [zero_add, pow_zero, mul_one]
      convert sum_Ioc_rpow_le N ht ht0 using 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [divisorFunctionT_order_one (Finset.mem_Ioc.mp hn).1, Nat.cast_one, one_mul]
  | succ h ih =>
      by_cases hN : N = 0
      · subst N
        simp [Real.zero_rpow ht1.ne']
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have hlog : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
      rw [sum_weightedDivisorFunctionT_succ]
      calc
        _ ≤ ∑ d ∈ Finset.Ioc 0 N, (d : ℝ)^t *
            (((N / d : ℕ) : ℝ)^(t + 1) / (t + 1) * (1 + Real.log N)^h) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
          have hq : 1 ≤ N / d := Nat.div_pos hdN hd0
          have hqR : (1 : ℝ) ≤ (N / d : ℕ) := by exact_mod_cast hq
          have hlogq : 0 ≤ 1 + Real.log (N / d : ℕ) := by linarith [Real.log_nonneg hqR]
          have hlogs : 1 + Real.log (N / d : ℕ) ≤ 1 + Real.log N := by
            have he : ((N / d : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N d
            exact add_le_add (le_refl 1) (Real.log_le_log (by linarith) he)
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact (ih (N / d)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlogq hlogs h) (by positivity))
        _ ≤ ∑ d ∈ Finset.Ioc 0 N, ((N : ℝ)^(t + 1) / (t + 1)) *
            (1 + Real.log N)^h * (d : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
          have hpow : ((N / d : ℕ) : ℝ)^(t + 1) ≤ ((N : ℝ) / d)^(t + 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le ht1.le
          calc
            _ ≤ (d : ℝ)^t * (((N : ℝ) / d)^(t + 1) / (t + 1) * (1 + Real.log N)^h) := by
              gcongr
            _ = _ := by
              have he := rpow_mul_div_rpow (N : ℝ) d t (Nat.cast_nonneg _) hdpos
              calc
                _ = ((d : ℝ)^t * ((N : ℝ) / d)^(t + 1)) / (t + 1) * (1 + Real.log N)^h := by ring
                _ = _ := by rw [he]; ring
        _ = (((N : ℝ)^(t + 1) / (t + 1)) * (1 + Real.log N)^h) *
            ∑ d ∈ Finset.Ioc 0 N, (d : ℝ)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (((N : ℝ)^(t + 1) / (t + 1)) * (1 + Real.log N)^h) *
            (1 + Real.log N) := by
          exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log N) (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- The same divisor estimate with a real cutoff and positive degree. -/
private lemma sum_divisorT_rpow_le_real (h : ℕ) (hh : 1 ≤ h) (Y : ℝ) (hY : 1 ≤ Y)
    {t : ℝ} (ht : -1 < t) (ht0 : t ≤ 0) :
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (divisorFunctionT h n : ℝ) * (n : ℝ)^t) ≤
      (Y^(t + 1) / (t + 1)) * (1 + Real.log Y)^(h - 1) := by
  have hfloor : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hfloorR : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hfloor
  have hfloorle : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hdeg : h - 1 + 1 = h := by omega
  have hb := sum_divisorT_rpow_le (h - 1) ⌊Y⌋₊ ht ht0
  rw [hdeg] at hb
  rw [Ioc_zero_eq_Icc_one] at hb
  apply hb.trans
  have hl : 0 ≤ 1 + Real.log (⌊Y⌋₊ : ℝ) := by linarith [Real.log_nonneg hfloorR]
  have hlogs := Real.log_le_log (by linarith : (0 : ℝ) < ⌊Y⌋₊) hfloorle
  have ht1 : 0 < t + 1 := by linarith
  gcongr

/-- The half-power divisor estimate used in the arithmetic transfer. -/
lemma sum_divisorT_inv_sqrt_le (h : ℕ) (hh : 1 ≤ h) (Y : ℝ) (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (divisorFunctionT h n : ℝ) * (n : ℝ)^(-(1 / 2 : ℝ))) ≤
      2 * Real.sqrt Y * (1 + Real.log Y)^(h - 1) := by
  have hb := sum_divisorT_rpow_le_real h hh Y hY (t := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hb ⊢
  rw [Real.sqrt_eq_rpow]
  convert hb using 1; ring

/-- For positive integers `a, b, n`, `d_a(n) d_b(n) ≤ d_{ab}(n)`. -/
theorem divisorFunction_mul_le (a b n : ℕ) :
    divisorFunction a n * divisorFunction b n ≤ divisorFunction (a * b) n := by
  simpa [divisorFunction_eq_T] using divisorFunctionT_product_le a b n


section

open MeasureTheory Set
open Metric Filter
open scoped Topology Interval Real

lemma divisorFunction_two_le_sq (n : ℕ) : (divisorFunction 2 n : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : divisorFunction 2 n ≤ n ^ 2 := by
    unfold divisorFunction
    split_ifs with hn
    · exact Nat.zero_le _
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset]
      simp
  exact_mod_cast h

end

end AnalyticRankExpDecay

end
