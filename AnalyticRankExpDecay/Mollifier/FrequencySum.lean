module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.SecondMoment.ShiftedSecondNorm
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The mean-square frequency sum

For `1 ≤ t ≤ T` write `sgn c t = k₁ r²` with `r = squareRootOfSquarePart (sgn c t)`. The weight
`|c_c(t)|` (`squarefreeRamanujanFactor`) is at most `∏_{p ∣ c, p ∣ r} p`, a prime dividing `c` and
`t` dividing `r` since `c` is squarefree. Grouping the `t` by `r`, the map `t ↦ Δ(k₁)` is injective
into the fundamental discriminants of modulus at most `4cT/r²`, where the primitive pair moment
`primitive_shifted_product_moment` applies. The remaining sum over `r` is grouped by the set `S` of
primes of `c` dividing `r`: writing `r = (∏_S p) r'` gives at most `2^{ω(c)} 8^{ω(vb)} K` with
`K = ∑_{r'} 8^{ω(r')}/r'²`, which converges since `8^{ω(n)} ≤ 8^{64} √n`.

## Main results

* `frequencyPairSum_le`: `∑_{t ≤ T} |c_c(t)| 8^{ω(vbr)} |L(z₁, g ⊗ χ_{Δ(k₁)}) L(z₂, g ⊗ χ_{Δ(k₁)})|
  ≪_g ε^{-2} c T 72^{ω(vb)} ∏ᵢ (1 + |Im zᵢ|)²` for `ε ≤ Re zᵢ - 1/2 ≤ 1/8`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
* *Exponential tails for analytic ranks of quadratic twists*, Corollary 5.4 (the primitive pair
  moment).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- `8^{ω(n)} ≤ 8^{64} √n`: the primes `p ≥ 64` dividing `n` each contribute `8 ≤ √p`. -/
private lemma eight_pow_card_primeFactors_le (n : ℕ) (hn : n ≠ 0) :
    (8 : ℝ) ^ n.primeFactors.card ≤ 8 ^ 64 * Real.sqrt n := by
  classical
  set A := n.primeFactors.filter (· < 64)
  set B := n.primeFactors.filter (fun p => ¬ p < 64)
  have hcard : n.primeFactors.card = A.card + B.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hA : A.card ≤ 64 :=
    (Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans
      (Finset.card_range 64).le
  have hB : (8 : ℝ) ^ B.card ≤ Real.sqrt (∏ p ∈ B, (p : ℝ)) := by
    rw [Real.sqrt_prod _ (fun _ _ => by positivity), ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    have h64 : (64 : ℝ) ≤ p := by exact_mod_cast not_lt.mp (Finset.mem_filter.mp hp).2
    have : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt h64
  have hBn : (∏ p ∈ B, (p : ℝ)) ≤ n := by
    have hd : ∏ p ∈ B, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset B n.primeFactors id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  calc (8 : ℝ) ^ n.primeFactors.card = 8 ^ A.card * 8 ^ B.card := by rw [hcard, pow_add]
    _ ≤ 8 ^ 64 * Real.sqrt n :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hA) (hB.trans (Real.sqrt_le_sqrt hBn))
          (by positivity) (by positivity)

private lemma summable_eight_pow_card_div_sq :
    Summable (fun n : ℕ => (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2 : ℝ)) < -1)).mul_left (8 ^ 64))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := eight_pow_card_primeFactors_le n hn.ne'
    have hsq : Real.sqrt n / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hn']
      norm_num
    calc (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 ≤ 8 ^ 64 * Real.sqrt n / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = 8 ^ 64 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_div_assoc, hsq]

/-- The sum over `r` of `(∏_{p ∣ c, p ∣ r} p) 8^{ω(vbr)} / r²` is at most `72^{ω(vb)} K`. -/
private lemma sum_radical_weight_le (v b c M : ℕ) (hv : v ≠ 0) (hb : b ≠ 0) (hcb : c ∣ b) :
    ∑ ρ ∈ Finset.Icc 1 M, (∏ p ∈ c.primeFactors.filter (· ∣ ρ), (p : ℝ)) *
        (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2 ≤
      (72 : ℝ) ^ (v * b).primeFactors.card *
        ∑' n : ℕ, (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 := by
  classical
  have hc0 : c ≠ 0 := fun h => hb (Nat.eq_zero_of_zero_dvd (h ▸ hcb))
  set W := (8 : ℝ) ^ (v * b).primeFactors.card
  set K := ∑' n : ℕ, (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2
  have hK := summable_eight_pow_card_div_sq
  have hKpart : ∀ s : Finset ℕ, ∑ n ∈ s, (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 ≤ K :=
    fun s => hK.sum_le_tsum s (fun n _ => by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ => c.primeFactors.filter (· ∣ ρ))
    (t := c.primeFactors.powerset) (fun ρ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  have hS : ∀ S ∈ c.primeFactors.powerset,
      ∑ ρ ∈ (Finset.Icc 1 M).filter (fun ρ => c.primeFactors.filter (· ∣ ρ) = S),
          (∏ p ∈ c.primeFactors.filter (· ∣ ρ), (p : ℝ)) *
            (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2 ≤ W * K := by
    intro S hS
    have hSc : S ⊆ c.primeFactors := Finset.mem_powerset.mp hS
    set gS : ℕ := ∏ p ∈ S, p with hgS
    have hgS0 : 0 < gS := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (hSc hp)).pos
    have hfib : ∀ ρ ∈ (Finset.Icc 1 M).filter (fun ρ => c.primeFactors.filter (· ∣ ρ) = S),
        gS ∣ ρ ∧ (∏ p ∈ c.primeFactors.filter (· ∣ ρ), (p : ℝ)) = gS := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      refine ⟨?_, by rw [hρ.2, hgS, Nat.cast_prod]⟩
      refine Finset.prod_primes_dvd ρ (fun p hp => (Nat.prime_of_mem_primeFactors (hSc hp)).prime)
        fun p hp => ?_
      rw [← hρ.2] at hp
      exact (Finset.mem_filter.mp hp).2
    calc ∑ ρ ∈ (Finset.Icc 1 M).filter (fun ρ => c.primeFactors.filter (· ∣ ρ) = S),
            (∏ p ∈ c.primeFactors.filter (· ∣ ρ), (p : ℝ)) *
              (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2
        = ∑ ρ ∈ (Finset.Icc 1 M).filter (fun ρ => c.primeFactors.filter (· ∣ ρ) = S),
            (gS : ℝ) * (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun ρ hρ => by rw [(hfib ρ hρ).2]
      _ ≤ ∑ ρ ∈ (Finset.Icc 1 M).image (gS * ·),
            (gS : ℝ) * (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro ρ hρ
          obtain ⟨hdv, -⟩ := hfib ρ hρ
          rw [Finset.mem_filter, Finset.mem_Icc] at hρ
          obtain ⟨q, rfl⟩ := hdv
          refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos q with h | h
            · rw [h, mul_zero] at hρ; omega
            · exact h
          · exact (Nat.le_mul_of_pos_left q hgS0).trans hρ.1.2
      _ = ∑ q ∈ Finset.Icc 1 M,
            (gS : ℝ) * (8 : ℝ) ^ (v * b * (gS * q)).primeFactors.card / ((gS * q : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hgS0 h]
      _ ≤ ∑ q ∈ Finset.Icc 1 M, W * ((8 : ℝ) ^ q.primeFactors.card / (q : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
          have hgr : (1 : ℝ) ≤ gS := by exact_mod_cast hgS0
          -- the primes of `gS` divide `b`
          have hω : (v * b * (gS * q)).primeFactors.card ≤
              (v * b).primeFactors.card + q.primeFactors.card := by
            have hsub : (v * b * (gS * q)).primeFactors ⊆
                (v * b).primeFactors ∪ q.primeFactors := by
              rw [Nat.primeFactors_mul (by positivity) (by positivity),
                Nat.primeFactors_mul hgS0.ne' (by omega)]
              intro p hp
              rcases Finset.mem_union.mp hp with h | h
              · exact Finset.mem_union_left _ h
              rcases Finset.mem_union.mp h with h | h
              · refine Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
                  ⟨Nat.prime_of_mem_primeFactors h, ?_, by positivity⟩)
                have h1 : p ∣ gS := Nat.dvd_of_mem_primeFactors h
                have h2 : gS ∣ c := Finset.prod_primes_dvd c
                  (fun p hp => (Nat.prime_of_mem_primeFactors (hSc hp)).prime)
                  (fun p hp => Nat.dvd_of_mem_primeFactors (hSc hp))
                exact (h1.trans (h2.trans hcb)).mul_left v
              · exact Finset.mem_union_right _ h
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h8 : (8 : ℝ) ^ (v * b * (gS * q)).primeFactors.card ≤
              W * (8 : ℝ) ^ q.primeFactors.card := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hω
          push_cast
          rw [mul_pow, mul_div_assoc]
          calc (gS : ℝ) * ((8 : ℝ) ^ (v * b * (gS * q)).primeFactors.card /
                ((gS : ℝ) ^ 2 * (q : ℝ) ^ 2))
              ≤ (gS : ℝ) * (W * (8 : ℝ) ^ q.primeFactors.card / ((gS : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
                gcongr
            _ = W * ((8 : ℝ) ^ q.primeFactors.card / (q : ℝ) ^ 2) / gS := by
                field_simp
            _ ≤ W * ((8 : ℝ) ^ q.primeFactors.card / (q : ℝ) ^ 2) :=
                div_le_self (by positivity) hgr
      _ = W * ∑ q ∈ Finset.Icc 1 M, (8 : ℝ) ^ q.primeFactors.card / (q : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ W * K := mul_le_mul_of_nonneg_left (hKpart _) (by positivity)
  calc _ ≤ ∑ S ∈ c.primeFactors.powerset, W * K := Finset.sum_le_sum hS
    _ = (2 : ℝ) ^ c.primeFactors.card * W * K := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (72 : ℝ) ^ (v * b).primeFactors.card * K := by
        have hK0 : 0 ≤ K := tsum_nonneg fun n => by positivity
        refine mul_le_mul_of_nonneg_right ?_ hK0
        have hcard : c.primeFactors.card ≤ (v * b).primeFactors.card :=
          Finset.card_le_card (Nat.primeFactors_mono (hcb.mul_left v) (by positivity))
        calc (2 : ℝ) ^ c.primeFactors.card * W ≤ 9 ^ (v * b).primeFactors.card * W := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 9) _).trans
                (pow_le_pow_right₀ (by norm_num) hcard)
          _ = (72 : ℝ) ^ (v * b).primeFactors.card := by
              rw [show (72 : ℝ) = 9 * 8 by norm_num, mul_pow]



/-- Let `v, b, c` be positive odd integers, `c` squarefree, `c ∣ b`; `T ≥ 1`, `ε ∈ {-1, 1}` (here
`sgn`), `0 < ε' ≤ 1/8` (here `ε`). For each integer `1 ≤ t ≤ T` write `sgn · c · t = k₁ r²`
(`r = squareRootOfSquarePart (sgn c t)`, `k₁ = sgn c t / r²`). If
`ε ≤ Re zᵢ - 1/2 ≤ 1/8` then
`∑_{1 ≤ t ≤ T} |c_c(t)| 8^{ω(vbr)} |L(z₁, g⊗χ_{Δ(k₁)}) L(z₂, g⊗χ_{Δ(k₁)})|
  ≪_g ε^{-2} c T 72^{ω(vb)} ∏ᵢ (1 + |Im zᵢ|)²`,
the implied constant depending only on `g`. -/
theorem frequencyPairSum_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v b c : ℕ) (T : ℝ) (sgn : ℤ) (ε : ℝ) (z₁ z₂ : ℂ),
      Odd v → Odd b → Odd c → Squarefree c → c ∣ b → 1 ≤ T → (sgn = 1 ∨ sgn = -1) →
      0 < ε → ε ≤ 1 / 8 →
      ε ≤ z₁.re - 1 / 2 → z₁.re - 1 / 2 ≤ 1 / 8 →
      ε ≤ z₂.re - 1 / 2 → z₂.re - 1 / 2 ≤ 1 / 8 →
        ∑ t ∈ Finset.Icc 1 ⌊T⌋₊,
            |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| *
              (8 : ℝ) ^ (v * b * squareRootOfSquarePart
                  (sgn * (c : ℤ) * (t : ℤ))).primeFactors.card *
              ‖twistL g
                    (frequencyDiscriminant
                      (sgn * (c : ℤ) * (t : ℤ) /
                        ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₁ *
                  twistL g
                    (frequencyDiscriminant
                      (sgn * (c : ℤ) * (t : ℤ) /
                        ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₂‖ ≤
          C * ε ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ (v * b).primeFactors.card *
            ((1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hpair⟩ := primitive_shifted_product_moment hRP g
  set K := ∑' n : ℕ, (8 : ℝ) ^ n.primeFactors.card / (n : ℝ) ^ 2 with hKdef
  have hK0 : 0 ≤ K := tsum_nonneg fun n => by positivity
  refine ⟨4 * C₀ * K, by positivity, ?_⟩
  intro v b c T sgn ε z₁ z₂ hv hb hc hcsq hcb hT hsgn hε hε8 h1l h1u h2l h2u
  have hv0 : v ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hv
  have hb0 : b ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hb
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hc)
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with h | h <;> omega
  have habs : |(sgn : ℝ)| = 1 := by rcases hsgn with h | h <;> simp [h]
  set τ := (1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set E := ε ^ (-(2 : ℤ)) with hE
  have hE' : ε⁻¹ ^ 2 = E := by rw [hE, zpow_neg, inv_pow, zpow_ofNat]
  have hE0 : 0 ≤ E := by positivity
  set m : ℕ → ℤ := fun t => sgn * (c : ℤ) * (t : ℤ) with hm
  set r : ℕ → ℕ := fun t => squareRootOfSquarePart (m t) with hr
  set F : ℤ → ℝ := fun Δ => ‖twistL g Δ z₁ * twistL g Δ z₂‖ with hF
  set Δf : ℕ → ℤ := fun t => frequencyDiscriminant (m t / ((r t : ℕ) : ℤ) ^ 2) with hΔf
  set N := ⌊T⌋₊
  set M := c * N
  have hm0 : ∀ t, 1 ≤ t → m t ≠ 0 := fun t ht => by
    simp only [hm]
    exact mul_ne_zero (mul_ne_zero hsgn0 (by exact_mod_cast (by omega : c ≠ 0)))
      (by exact_mod_cast (by omega : t ≠ 0))
  have hmabs : ∀ t, (m t).natAbs = c * t := fun t => by
    simp only [hm, Int.natAbs_mul, Int.natAbs_natCast]
    rcases hsgn with h | h <;> simp [h]
  -- the weight bound
  set G : ℕ → ℝ := fun ρ => ∏ p ∈ c.primeFactors.filter (· ∣ ρ), (p : ℝ) with hG
  have hG0 : ∀ ρ, 0 ≤ G ρ := fun ρ => Finset.prod_nonneg fun _ _ => by positivity
  have hweight : ∀ t, 1 ≤ t → |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| ≤ G (r t) := by
    intro t ht
    unfold squarefreeRamanujanFactor
    simp only [hG]
    rw [Finset.prod_filter]
    push_cast
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases hpt : p ∣ t
    · have hpr : p ∣ r t := by
        refine dvd_squareRootOfSquarePart (hm0 t ht) hpp ?_
        have h1 : (p : ℤ) ∣ c := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
        have h2 : (p : ℤ) ∣ t := by exact_mod_cast hpt
        have : (p : ℤ) ^ 2 ∣ (c : ℤ) * t := by rw [sq]; exact mul_dvd_mul h1 h2
        simp only [hm]
        rw [mul_assoc]
        exact this.mul_left _
      rw [ite_eq_left hpt, ite_eq_left hpr]
      have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [ite_eq_right hpt]
      have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      split_ifs <;> simp [this]
  -- range of `r`
  have hrM : ∀ t ∈ Finset.Icc 1 N, r t ∈ Finset.Icc 1 M := by
    intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    have hd := sq_squareRootOfSquarePart_dvd_natAbs (m t)
    rw [hmabs] at hd
    have h1 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
    have h0 : 1 ≤ r t := Nat.pos_of_ne_zero (squareRootOfSquarePart_ne_zero _)
    refine ⟨h0, ?_⟩
    calc r t ≤ r t ^ 2 := by nlinarith
      _ ≤ c * t := h1
      _ ≤ c * N := Nat.mul_le_mul_left c ht.2
  -- The weight.
  have hstep1 : ∑ t ∈ Finset.Icc 1 N,
      |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| *
        (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t) ≤
      ∑ t ∈ Finset.Icc 1 N, G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have := hweight t (Finset.mem_Icc.mp ht).1
    gcongr
  -- The fibres over `r`.
  have hfib : ∀ ρ ∈ Finset.Icc 1 M,
      ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ), F (Δf t) ≤
        C₀ * (4 * c * T / (ρ : ℝ) ^ 2) * E * τ := by
    intro ρ hρ
    have hρ1 : 1 ≤ ρ := (Finset.mem_Icc.mp hρ).1
    have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ1
    by_cases hne : ((Finset.Icc 1 N).filter (fun t => r t = ρ)).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
    set B : ℝ := 4 * c * T / (ρ : ℝ) ^ 2 with hB
    -- facts for `t` in the fibre
    have hk : ∀ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ),
        IsFundamental (Δf t) ∧ |(Δf t : ℝ)| ≤ B := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      have hm0t := hm0 t ht.1.1
      have hkr : m t = m t / ((r t : ℕ) : ℤ) ^ 2 * ((r t : ℕ) : ℤ) ^ 2 :=
        (div_sq_squareRootOfSquarePart_mul (m t)).symm
      refine ⟨isFundamental_frequencyDiscriminant
        (squarefree_div_sq_squareRootOfSquarePart hm0t), ?_⟩
      refine (abs_frequencyDiscriminant_le _).trans ?_
      have hkr' : ((m t : ℤ) : ℝ) = ((m t / ((r t : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) * (ρ : ℝ) ^ 2 := by
        rw [← ht.2]
        exact_mod_cast hkr
      have hmr : |((m t : ℤ) : ℝ)| = c * t := by
        simp only [hm]; push_cast
        rw [abs_mul, abs_mul, habs, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        ring
      have hkabs : |((m t / ((r t : ℕ) : ℤ) ^ 2 : ℤ) : ℝ)| = c * t / (ρ : ℝ) ^ 2 := by
        rw [eq_div_iff (by positivity), ← hmr, hkr', abs_mul, abs_of_nonneg (sq_nonneg (ρ : ℝ))]
      rw [hkabs, hB]
      have htT : (t : ℝ) ≤ T := (Nat.cast_le.mpr ht.1.2).trans (Nat.floor_le (by linarith))
      have : (c : ℝ) * t ≤ c * T := mul_le_mul_of_nonneg_left htT (by positivity)
      rw [show 4 * (c : ℝ) * T / (ρ : ℝ) ^ 2 = 4 * ((c : ℝ) * T / (ρ : ℝ) ^ 2) by ring]
      gcongr
    -- `B ≥ 1`
    obtain ⟨t₀, ht₀⟩ := hne
    have hB1 : 1 ≤ B := by
      have ht := ht₀
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      have hd := sq_squareRootOfSquarePart_dvd_natAbs (m t₀)
      rw [hmabs, show squareRootOfSquarePart (m t₀) = ρ from ht.2] at hd
      have h1 : ρ ^ 2 ≤ c * t₀ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
      have h2 : ((ρ : ℝ)) ^ 2 ≤ c * T := by
        have : ((ρ ^ 2 : ℕ) : ℝ) ≤ ((c * t₀ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this
        have htT : (t₀ : ℝ) ≤ T := (Nat.cast_le.mpr ht.1.2).trans (Nat.floor_le (by linarith))
        nlinarith [show (0 : ℝ) ≤ c by positivity]
      rw [hB, le_div_iff₀ (by positivity)]
      nlinarith
    -- injectivity of `t ↦ Δ(k₁(t))` on the fibre
    have hinj : Set.InjOn Δf ((Finset.Icc 1 N).filter (fun t => r t = ρ) : Set ℕ) := by
      intro t ht t' ht' h
      have ht1 := Finset.mem_filter.mp ht
      have ht1' := Finset.mem_filter.mp ht'
      have hkk := frequencyDiscriminant_injective h
      have e1 := div_sq_squareRootOfSquarePart_mul (m t)
      have e2 := div_sq_squareRootOfSquarePart_mul (m t')
      have hrr : r t = r t' := ht1.2.trans ht1'.2.symm
      have hmm : m t = m t' := by
        rw [← e1, ← e2]
        simp only [hr] at hrr hkk
        rw [hkk, hrr]
      simp only [hm] at hmm
      have hc0 : (sgn * (c : ℤ)) ≠ 0 := mul_ne_zero hsgn0 (by exact_mod_cast (by omega : c ≠ 0))
      have := mul_left_cancel₀ hc0 hmm
      exact_mod_cast this
    have hz : ∀ z : ℂ, (((1 / 2 + (z.re - 1 / 2) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) = z := by
      intro z
      apply Complex.ext <;> simp
    have hP := hpair B ε (z₁.re - 1 / 2) (z₂.re - 1 / 2) z₁.im z₂.im hB1 hε h1l h1u h2l h2u
    rw [hz, hz, hE'] at hP
    calc ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ), F (Δf t)
        = ∑ Δ ∈ ((Finset.Icc 1 N).filter (fun t => r t = ρ)).image Δf, F Δ := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ Δ ∈ (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun Δ : ℤ => IsFundamental Δ ∧ |(Δ : ℝ)| ≤ B),
            F Δ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro Δ hΔ
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hΔ
          obtain ⟨hfund, hle⟩ := hk t ht
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, hfund, hle⟩
          · have := (abs_le.mp hle).1
            have h' : ((-(Δf t) : ℤ) : ℝ) ≤ B := by push_cast; linarith
            have := Int.le_floor.mpr h'
            omega
          · exact Int.le_floor.mpr (le_of_abs_le hle)
      _ ≤ C₀ * B * E * τ := hP
  -- Assembling the bounds.
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)
    (g := r) hrM (f := fun t => G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t))
  have hfib2 : ∀ ρ ∈ Finset.Icc 1 M,
      ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ),
          G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t) ≤
        4 * C₀ * c * T * E * τ *
          (G ρ * (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2) := by
    intro ρ hρ
    have hρ1 : 1 ≤ ρ := (Finset.mem_Icc.mp hρ).1
    have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ1
    calc ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ),
          G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t)
        = G ρ * (8 : ℝ) ^ (v * b * ρ).primeFactors.card *
            ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ), F (Δf t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
      _ ≤ G ρ * (8 : ℝ) ^ (v * b * ρ).primeFactors.card *
            (C₀ * (4 * c * T / (ρ : ℝ) ^ 2) * E * τ) :=
          mul_le_mul_of_nonneg_left (hfib ρ hρ) (mul_nonneg (hG0 ρ) (by positivity))
      _ = _ := by field_simp
  have hmain := sum_radical_weight_le v b c M hv0 hb0 hcb
  calc ∑ t ∈ Finset.Icc 1 ⌊T⌋₊,
        |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| *
          (8 : ℝ) ^ (v * b * squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ))).primeFactors.card *
          ‖twistL g (frequencyDiscriminant (sgn * (c : ℤ) * (t : ℤ) /
                ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₁ *
            twistL g (frequencyDiscriminant (sgn * (c : ℤ) * (t : ℤ) /
                ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₂‖
      ≤ ∑ t ∈ Finset.Icc 1 N, G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t) :=
        hstep1
    _ = ∑ ρ ∈ Finset.Icc 1 M, ∑ t ∈ (Finset.Icc 1 N).filter (fun t => r t = ρ),
          G (r t) * (8 : ℝ) ^ (v * b * r t).primeFactors.card * F (Δf t) := hfiber.symm
    _ ≤ ∑ ρ ∈ Finset.Icc 1 M, 4 * C₀ * c * T * E * τ *
          (G ρ * (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2) :=
        Finset.sum_le_sum hfib2
    _ = 4 * C₀ * c * T * E * τ * ∑ ρ ∈ Finset.Icc 1 M,
          G ρ * (8 : ℝ) ^ (v * b * ρ).primeFactors.card / (ρ : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * C₀ * c * T * E * τ * ((72 : ℝ) ^ (v * b).primeFactors.card * K) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 4 * C₀ * K * E * (c : ℝ) * T * (72 : ℝ) ^ (v * b).primeFactors.card * τ := by ring

end AnalyticRankExpDecay

end
