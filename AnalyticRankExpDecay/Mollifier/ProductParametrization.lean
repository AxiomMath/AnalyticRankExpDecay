module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.NumberTheory.Divisors.Convolution
import AnalyticRankExpDecay.SecondMoment.FixedEstimates

/-!
# Products of two mollifiers: coefficient bounds and the parametrization of factorizations

The coefficients of the product of two finite mollifiers, `w_v = ∑_{u₁u₂ = v} k₁(u₁) k̄₂(u₂)`,
inherit the envelope `d₆(u) u^{-1/2}` of the factors as `d₁₂(v) v^{-1/2}` (divisor-function
convolution). The pairs `(n₁, n₂)` for which `v n₁ n₂` has a prescribed square part `b²` are
parametrized by quintuples `(d, e₁, e₂, r₁, r₂)` (`ProductParametrizationData`), and the
coefficient mass of the exceptional factor `e₁ e₂ = J` is at most `d₄(J)`.

## Main definitions

* `ProductParametrizationData`: the data `(d, e₁, e₂, r₁, r₂)` of one representation
  `v n₁ n₂ = a₀ d b² r₁ r₂`.

## Main results

* `norm_mollifierProductCoefficients_le`: `|w_v| ≤ C² L² log(2+L)² d₁₂(v) v^{-1/2}`.
* `existsUnique_productParametrizationData_iff`: `v n₁ n₂` (odd `n₁, n₂`) has square part `b²`
  if and only if `(n₁, n₂)` has exactly one parametrization.
* `sum_abs_normalizedHeckeCoeff_mul_le_divisorFunction`:
  `∑_{e₁ e₂ = J} |λ_g(e₁) λ_g(e₂)| ≤ d₄(J)`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The product coefficients as a Dirichlet convolution over `v.divisorsAntidiagonal`. -/
private theorem mollifierProductCoefficients_apply (k₁ k₂ : ℕ →₀ ℂ) (v : ℕ) :
    mollifierProductCoefficients k₁ k₂ v =
      ∑ x ∈ v.divisorsAntidiagonal, k₁ x.1 * (starRingEnd ℂ) (k₂ x.2) := by
  classical
  unfold mollifierProductCoefficients
  simp only [Finsupp.finsetSum_apply]
  have hinner : ∀ u1 ∈ k₁.support,
      (∑ u2 ∈ k₂.support, (if 0 < u1 ∧ 0 < u2 then
        Finsupp.single (u1 * u2) (k₁ u1 * (starRingEnd ℂ) (k₂ u2)) else 0) v) =
      if u1 ∈ v.divisors then k₁ u1 * (starRingEnd ℂ) (k₂ (v / u1)) else 0 := by
    intro u1 _
    by_cases hd : u1 ∈ v.divisors
    · rw [ite_eq_left hd]
      obtain ⟨hdv, hv⟩ := Nat.mem_divisors.mp hd
      have hu1 : 0 < u1 := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hv)
      have hterm : ∀ u2 : ℕ, (if 0 < u1 ∧ 0 < u2 then
          Finsupp.single (u1 * u2) (k₁ u1 * (starRingEnd ℂ) (k₂ u2)) else 0) v =
          if u2 = v / u1 then k₁ u1 * (starRingEnd ℂ) (k₂ u2) else 0 := by
        intro u2
        by_cases h2 : u2 = v / u1
        · subst h2
          have hpos : 0 < v / u1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hdv) hu1
          rw [ite_eq_left ⟨hu1, hpos⟩, ite_eq_left rfl, Nat.mul_div_cancel' hdv,
              Finsupp.single_eq_same]
        · rw [ite_eq_right h2]
          split_ifs with h
          · rw [Finsupp.single_apply, ite_eq_right]
            intro he
            apply h2
            rw [← he, Nat.mul_div_cancel_left _ hu1]
          · rfl
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hs
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hs, map_zero, mul_zero]
    · rw [ite_eq_right hd]
      refine Finset.sum_eq_zero fun u2 _ => ?_
      split_ifs with h
      · rw [Finsupp.single_apply, ite_eq_right]
        intro he
        apply hd
        rw [Nat.mem_divisors]
        refine ⟨⟨u2, he.symm⟩, ?_⟩
        rw [← he]
        exact (Nat.mul_pos h.1 h.2).ne'
      · rfl
  rw [Finset.sum_congr rfl hinner, Nat.sum_divisorsAntidiagonal
    (fun a b => k₁ a * (starRingEnd ℂ) (k₂ b)), ← Finset.sum_filter]
  refine Finset.sum_subset (fun u hu => (Finset.mem_filter.mp hu).2) ?_ |>.trans ?_
  · intro u hu hn
    have : u ∉ k₁.support := fun h => hn (Finset.mem_filter.mpr ⟨h, hu⟩)
    rw [Finsupp.notMem_support_iff.mp this, zero_mul]
  · rfl

/-- **Product bound for the mollifier coefficients**.
If the
coefficients `k₁, k₂` of two finite mollifiers are bounded by the envelope
`C L log(2 + L) d₆(u) u^{-1/2}`, then the coefficients `w_v = ∑_{u₁u₂ = v} k₁(u₁) conj(k₂(u₂))`
of their product satisfy `|w_v| ≤ C² L² log(2+L)² d₁₂(v) v^{-1/2}`. This is stated for every
`v` (§5.3 of *Exponential tails for analytic ranks of quadratic twists* asks for `v ≤ U²` when
the supports lie in `u ≤ U`; the bound does not use the supports). -/
theorem norm_mollifierProductCoefficients_le (C L : ℝ) (k₁ k₂ : ℕ →₀ ℂ)
    (h₁ : ∀ u : ℕ, ‖k₁ u‖ ≤
      C * L * Real.log (2 + L) * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)))
    (h₂ : ∀ u : ℕ, ‖k₂ u‖ ≤
      C * L * Real.log (2 + L) * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)))
    (v : ℕ) :
    ‖mollifierProductCoefficients k₁ k₂ v‖ ≤
      C ^ 2 * L ^ 2 * Real.log (2 + L) ^ 2 * (divisorFunction 12 v : ℝ) *
        (v : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [mollifierProductCoefficients_apply]
  set K := C * L * Real.log (2 + L)
  have hE : ∀ (k : ℕ →₀ ℂ), (∀ u : ℕ, ‖k u‖ ≤
      K * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ))) → ∀ u : ℕ, ‖k u‖ ≤
      K * ((divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro k hk u
    rw [← mul_assoc]
    exact hk u
  calc ‖∑ x ∈ v.divisorsAntidiagonal, k₁ x.1 * (starRingEnd ℂ) (k₂ x.2)‖
      ≤ ∑ x ∈ v.divisorsAntidiagonal, ‖k₁ x.1 * (starRingEnd ℂ) (k₂ x.2)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ v.divisorsAntidiagonal,
        (K * ((divisorFunction 6 x.1 : ℝ) * (x.1 : ℝ) ^ (-(1 / 2 : ℝ)))) *
        (K * ((divisorFunction 6 x.2 : ℝ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      gcongr with x hx
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hE k₁ h₁ x.1) (hE k₂ h₂ x.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hE k₁ h₁ x.1))
    _ = K ^ 2 * ∑ x ∈ v.divisorsAntidiagonal,
        ((divisorFunction 6 x.1 : ℝ) * (x.1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        ((divisorFunction 6 x.2 : ℝ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      rw [divisorFunction_convolution_rpow]
      simp only [K]
      ring

/-- The data of one representation in `existsUnique_productParametrizationData_iff`: with `A = a₀
d`,
`a₀ = a₀(v,b)`, the quintuple `(d, e₁, e₂, r₁, r₂)` satisfies `d ∣ rad(b)`, `v ∣ A b²`,
`e₁ e₂ = A b² / v`, `n = r₁ r₂` squarefree with `(n, 2vb) = 1`, `(r₁, r₂) = 1`, and
`n₁ = e₁ r₁`, `n₂ = e₂ r₂`. -/
def ProductParametrizationData (v b n₁ n₂ d e₁ e₂ r₁ r₂ : ℕ) : Prop :=
  d ∣ natRadical b ∧
  v ∣ (outsideSquarepartRadical v b * d) * b ^ 2 ∧
  v * (e₁ * e₂) = (outsideSquarepartRadical v b * d) * b ^ 2 ∧
  Squarefree (r₁ * r₂) ∧ Nat.Coprime (r₁ * r₂) (2 * v * b) ∧ Nat.Coprime r₁ r₂ ∧
  n₁ = e₁ * r₁ ∧ n₂ = e₂ * r₂

/-- **Parametrization of the ordered factorizations** (which assumes moreover `v_p(v) ≤ 1` whenever
`p ∤ b`; that hypothesis is not needed). For
odd positive `v, b`, an ordered pair `(n₁, n₂)` of odd positive integers such that
`ℓ = v n₁ n₂` has square part `b²` (that is, `ℓ = m b²` with `m` squarefree) is represented
uniquely as `ℓ = A b² n`, `A = a₀ d`, `a₀ = ∏_{p ∣ v, p ∤ b} p`, `d ∣ rad(b)`, `v ∣ A b²`,
`n₁ = e₁ r₁`, `n₂ = e₂ r₂`, `e₁ e₂ = A b² / v`, `r₁ r₂ = n`, `n` squarefree, `(n, 2vb) = 1`,
`(r₁, r₂) = 1`. Precisely: `(n₁, n₂)` is such a pair if and only if there is exactly one
quintuple `(d, e₁, e₂, r₁, r₂)` with these properties (`ProductParametrizationData`). -/
theorem existsUnique_productParametrizationData_iff (v b : ℕ) (hv : Odd v) (hb : Odd b)
    (n₁ n₂ : ℕ) :
    (Odd n₁ ∧ Odd n₂ ∧ ∃ m : ℕ, Squarefree m ∧ v * n₁ * n₂ = m * b ^ 2) ↔
      ∃! x : ℕ × ℕ × ℕ × ℕ × ℕ,
        ProductParametrizationData v b n₁ n₂ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  classical
  have hv0 : v ≠ 0 := hv.pos.ne'
  have hb0 : b ≠ 0 := hb.pos.ne'
  have ha0v : outsideSquarepartRadical v b ∣ v := outsideSquarepartRadical_dvd v b
  have ha0b : Nat.Coprime (outsideSquarepartRadical v b) b := coprime_outsideSquarepartRadical v b
  have hRb : natRadical b ∣ b := Nat.prod_primeFactors_dvd b
  have ha0pos : 0 < outsideSquarepartRadical v b := Nat.pos_of_dvd_of_pos ha0v hv.pos
  -- what the data determine
  have hdet : ∀ d e₁ e₂ r₁ r₂, ProductParametrizationData v b n₁ n₂ d e₁ e₂ r₁ r₂ →
      v * n₁ * n₂ = (outsideSquarepartRadical v b * d * (r₁ * r₂)) * b ^ 2 ∧
      d = Nat.gcd (outsideSquarepartRadical v b * d * (r₁ * r₂)) (natRadical b) ∧
      r₁ = Nat.gcd n₁ (r₁ * r₂) ∧ r₂ = Nat.gcd n₂ (r₁ * r₂) ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < d := by
    rintro d e₁ e₂ r₁ r₂ ⟨hd, -, hvee, hsq, hcop, hr12, rfl, rfl⟩
    have hr0 : r₁ * r₂ ≠ 0 := hsq.ne_zero
    have hcv : Nat.Coprime (r₁ * r₂) v :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * b * v = 2 * v * b)) hcop
    have hcb : Nat.Coprime (r₁ * r₂) b :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro_left (2 * v) rfl) hcop
    have hcAb : ∀ r, r ∣ r₁ * r₂ →
        Nat.Coprime r (outsideSquarepartRadical v b * d * b ^ 2) := by
      intro r hr
      have h1 := Nat.Coprime.coprime_dvd_left hr hcv
      have h2 := Nat.Coprime.coprime_dvd_left hr hcb
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (h1.coprime_dvd_right ha0v)
        (h2.coprime_dvd_right (hd.trans hRb))) (h2.pow_right 2)
    have hd0 : 0 < d :=
      Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors b).ne_zero)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hd0⟩
    · calc v * (e₁ * r₁) * (e₂ * r₂) = (v * (e₁ * e₂)) * (r₁ * r₂) := by ring
        _ = _ := by rw [hvee]; ring
    · rw [show outsideSquarepartRadical v b * d * (r₁ * r₂) =
          d * (outsideSquarepartRadical v b * (r₁ * r₂)) by ring,
        Nat.Coprime.gcd_mul_right_cancel d
          (Nat.Coprime.coprime_dvd_right hRb (Nat.Coprime.mul_left ha0b hcb)),
        Nat.gcd_eq_left hd]
    · have hce : Nat.Coprime e₁ r₂ :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro (e₂ * v) (by rw [← hvee]; ring))
          (hcAb r₂ (dvd_mul_left r₂ r₁)).symm
      rw [mul_comm e₁ r₁, Nat.gcd_mul_left, hce, mul_one]
    · have hce : Nat.Coprime e₂ r₁ :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro (e₁ * v) (by rw [← hvee]; ring))
          (hcAb r₁ (dvd_mul_right r₁ r₂)).symm
      rw [mul_comm e₂ r₂, mul_comm r₁ r₂, Nat.gcd_mul_left, hce, mul_one]
    · exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hr0)
    · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hr0)
  -- uniqueness
  have huniq : ∀ x y : ℕ × ℕ × ℕ × ℕ × ℕ,
      ProductParametrizationData v b n₁ n₂ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 →
      ProductParametrizationData v b n₁ n₂ y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 → x = y := by
    rintro ⟨d, e₁, e₂, r₁, r₂⟩ ⟨d', e₁', e₂', r₁', r₂'⟩ hx hy
    dsimp only at hx hy
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hdet _ _ _ _ _ hx
    obtain ⟨hy1, hy2, hy3, hy4, -, -, -⟩ := hdet _ _ _ _ _ hy
    have hM : outsideSquarepartRadical v b * d * (r₁ * r₂) =
        outsideSquarepartRadical v b * d' * (r₁' * r₂') :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hb.pos 2) (hx1.symm.trans hy1)
    have hdd : d = d' := by rw [hx2, hy2, hM]
    subst hdd
    have hrr : r₁ * r₂ = r₁' * r₂' :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha0pos hx7) hM
    have h1 : r₁ = r₁' := by rw [hx3, hy3, hrr]
    have h2 : r₂ = r₂' := by rw [hx4, hy4, hrr]
    subst h1 h2
    obtain ⟨-, -, -, -, -, -, he1, he2⟩ := hx
    obtain ⟨-, -, -, -, -, -, he1', he2'⟩ := hy
    have : e₁ = e₁' := Nat.eq_of_mul_eq_mul_right hx5 (he1.symm.trans he1')
    have : e₂ = e₂' := Nat.eq_of_mul_eq_mul_right hx6 (he2.symm.trans he2')
    subst e₁ e₂
    rfl
  constructor
  · rintro ⟨hn₁, hn₂, m, hm, hvm⟩
    set a₀ := outsideSquarepartRadical v b with ha₀
    set R := natRadical b with hR
    set d := Nat.gcd m R with hd_def
    have hdR : d ∣ R := Nat.gcd_dvd_right m R
    have ha0d : Nat.Coprime a₀ d := ha0b.coprime_dvd_right (hdR.trans hRb)
    have hvdvd : v ∣ m * b ^ 2 := ⟨n₁ * n₂, by rw [← hvm]; ring⟩
    have hA : a₀ * d ∣ m :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ha0d (outsideSquarepartRadical_dvd_of_dvd_mul_sq hvdvd)
          (Nat.gcd_dvd_left m R)
    set n := m / (a₀ * d) with hn_def
    have hmn : m = a₀ * d * n := (Nat.mul_div_cancel' hA).symm
    have hsqAn : Squarefree (a₀ * d * n) := hmn ▸ hm
    have hnsq : Squarefree n := hsqAn.of_mul_right
    have hn0 : n ≠ 0 := hnsq.ne_zero
    have hno_sq : ∀ p : ℕ, p.Prime → ¬ (p * p ∣ a₀ * d * n) := fun p hp h =>
      hp.one_lt.ne' (Nat.isUnit_iff.mp (hsqAn p h))
    have hnb : Nat.Coprime n b := by
      refine Nat.coprime_of_dvd fun p hp hpn hpb => ?_
      have hpR : p ∣ R := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
      have hpm : p ∣ m := hpn.trans ⟨a₀ * d, by rw [hmn]; ring⟩
      have hpd : p ∣ d := Nat.dvd_gcd hpm hpR
      exact hno_sq p hp (Dvd.dvd.mul_left (Nat.mul_dvd_mul hpd hpn) a₀ |>.trans
        (by rw [mul_assoc]))
    have hnv : Nat.Coprime n v := by
      refine Nat.coprime_of_dvd fun p hp hpn hpv => ?_
      by_cases hpb : p ∣ b
      · exact (Nat.Prime.coprime_iff_not_dvd hp).mp
          (Nat.Coprime.coprime_dvd_left hpn hnb) hpb
      · have hpa : p ∣ a₀ := Finset.dvd_prod_of_mem _
          (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpv, hv0⟩, hpb⟩)
        exact hno_sq p hp ((Nat.mul_dvd_mul hpa hpn).trans ⟨d, by ring⟩)
    have hmodd : Odd m := by
      have : Odd (m * b ^ 2) := hvm ▸ (hv.mul hn₁).mul hn₂
      exact (Nat.odd_mul.mp this).1
    have hnodd : Odd n := hmodd.of_dvd_nat ⟨a₀ * d, by rw [hmn]; ring⟩
    have hn2 : Nat.Coprime n 2 := (Nat.coprime_two_left.mpr hnodd).symm
    have hn2vb : Nat.Coprime n (2 * v * b) := (hn2.mul_right hnv).mul_right hnb
    have hnAb : Nat.Coprime n (a₀ * d * b ^ 2) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (hnv.coprime_dvd_right ha0v)
        (hnb.coprime_dvd_right (hdR.trans hRb))) (hnb.pow_right 2)
    have hvAb : v ∣ a₀ * d * b ^ 2 :=
      Nat.Coprime.dvd_of_dvd_mul_right hnv.symm ⟨n₁ * n₂, by
        rw [show v * (n₁ * n₂) = v * n₁ * n₂ by ring, hvm, hmn]; ring⟩
    set K := a₀ * d * b ^ 2 / v with hK_def
    have hK : v * K = a₀ * d * b ^ 2 := Nat.mul_div_cancel' hvAb
    have hn12 : n₁ * n₂ = K * n := by
      apply Nat.eq_of_mul_eq_mul_left hv.pos
      calc v * (n₁ * n₂) = v * n₁ * n₂ := by ring
        _ = (a₀ * d * b ^ 2) * n := by rw [hvm, hmn]; ring
        _ = v * (K * n) := by rw [← hK]; ring
    have hKn : Nat.Coprime K n :=
      Nat.Coprime.coprime_dvd_left (Dvd.intro_left v hK) hnAb.symm
    set r₁ := Nat.gcd n₁ n with hr₁
    set r₂ := Nat.gcd n₂ n with hr₂
    have hr12c : Nat.Coprime r₁ r₂ := by
      refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
      have hp1 : p ∣ n₁ := h1.trans (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ n₂ := h2.trans (Nat.gcd_dvd_left _ _)
      have hpn : p ∣ n := h1.trans (Nat.gcd_dvd_right _ _)
      have hpK : Nat.Coprime p K := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpK =>
        (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.coprime_dvd_left hpK hKn) hpn
      have hpp : p * p ∣ K * n := hn12 ▸ Nat.mul_dvd_mul hp1 hp2
      have := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_left hpK hpK) hpp
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hnsq p this))
    have hrn : r₁ * r₂ = n := by
      apply Nat.dvd_antisymm
      · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hr12c (Nat.gcd_dvd_right _ _)
          (Nat.gcd_dvd_right _ _)
      · have : n ∣ Nat.gcd n n₁ * Nat.gcd n n₂ :=
          Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr ⟨K, by rw [hn12]; ring⟩
        rwa [Nat.gcd_comm n n₁, Nat.gcd_comm n n₂] at this
    have he₁ : n₁ / r₁ * r₁ = n₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have he₂ : n₂ / r₂ * r₂ = n₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have he12 : n₁ / r₁ * (n₂ / r₂) = K := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0)
      calc n₁ / r₁ * (n₂ / r₂) * n = (n₁ / r₁ * r₁) * (n₂ / r₂ * r₂) := by rw [← hrn]; ring
        _ = K * n := by rw [he₁, he₂, hn12]
    refine ⟨(d, n₁ / r₁, n₂ / r₂, r₁, r₂), ⟨hdR, hvAb, ?_, ?_, ?_, hr12c, he₁.symm, he₂.symm⟩,
      fun y hy => (huniq _ _ ⟨hdR, hvAb, ?_, ?_, ?_, hr12c, he₁.symm, he₂.symm⟩ hy).symm⟩
    all_goals first
      | (simp only; rw [he12, hK])
      | (simp only; rw [hrn]; exact hnsq)
      | (simp only; rw [hrn]; exact hn2vb)
  · rintro ⟨⟨d, e₁, e₂, r₁, r₂⟩, hx, -⟩
    dsimp only at hx
    obtain ⟨hx1, -, -, -, -, -, -⟩ := hdet _ _ _ _ _ hx
    obtain ⟨hd, -, hvee, hsq, hcop, hr12, he1, he2⟩ := hx
    have hcv : Nat.Coprime (r₁ * r₂) v :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ (by ring : 2 * b * v = 2 * v * b)) hcop
    have hcb : Nat.Coprime (r₁ * r₂) b :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro_left (2 * v) rfl) hcop
    have hc2 : Nat.Coprime (r₁ * r₂) 2 :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro (v * b) (by ring)) hcop
    have hrodd : Odd (r₁ * r₂) := Nat.coprime_two_left.mp hc2.symm
    have hdodd : Odd d := hb.of_dvd_nat (hd.trans hRb)
    have ha0odd : Odd (outsideSquarepartRadical v b) := hv.of_dvd_nat ha0v
    have heodd : Odd (e₁ * e₂) := by
      have : Odd (v * (e₁ * e₂)) := hvee ▸ (ha0odd.mul hdodd).mul (hb.pow)
      exact (Nat.odd_mul.mp this).2
    refine ⟨?_, ?_, outsideSquarepartRadical v b * d * (r₁ * r₂), ?_, hx1⟩
    · rw [he1]; exact (Nat.odd_mul.mp heodd).1.mul (Nat.odd_mul.mp hrodd).1
    · rw [he2]; exact (Nat.odd_mul.mp heodd).2.mul (Nat.odd_mul.mp hrodd).2
    · have hsqA : Squarefree (outsideSquarepartRadical v b * d) :=
        (Nat.squarefree_mul (ha0b.coprime_dvd_right (hd.trans hRb))).mpr
          ⟨squarefree_outsideSquarepartRadical v b,
              (Nat.squarefree_prod_primeFactors b).squarefree_of_dvd hd⟩
      refine (Nat.squarefree_mul ?_).mpr ⟨hsqA, hsq⟩
      exact (Nat.Coprime.mul_right (hcv.coprime_dvd_right ha0v)
        (hcb.coprime_dvd_right (hd.trans hRb))).symm

/-- **Mass of the exceptional coefficients**. For
`J ≥ 1`, `∑_{e₁ e₂ = J} |λ_g(e₁) λ_g(e₂)| ≤ d₄(J)`, the sum running over ordered pairs. -/
theorem sum_abs_normalizedHeckeCoeff_mul_le_divisorFunction (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (J : ℕ) :
    ∑ x ∈ J.divisorsAntidiagonal, |normalizedHeckeCoeff g x.1| * |normalizedHeckeCoeff g x.2| ≤
      (divisorFunction 4 J : ℝ) := by
  calc ∑ x ∈ J.divisorsAntidiagonal, |normalizedHeckeCoeff g x.1| * |normalizedHeckeCoeff g x.2|
      ≤ ∑ x ∈ J.divisorsAntidiagonal,
          (divisorFunction 2 x.1 : ℝ) * (divisorFunction 2 x.2 : ℝ) := by
        gcongr with x hx
        · exact abs_normalizedHeckeCoeff_le_divisorFunction hRP g x.1
            (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx))
        · exact abs_normalizedHeckeCoeff_le_divisorFunction hRP g x.2
            (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
    _ = (divisorFunction 4 J : ℝ) := divisorFunction_convolution_real 2 2 J

end AnalyticRankExpDecay

end
