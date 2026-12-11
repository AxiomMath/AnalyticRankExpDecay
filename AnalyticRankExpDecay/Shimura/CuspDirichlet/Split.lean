module

public import Mathlib.NumberTheory.LSeries.Convolution

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount

import AnalyticRankExpDecay.Shimura.CuspDirichlet.KFormula

/-!
# Splitting `∑_{N ∣ c} β_m(c) c^{-w}` into its `N`-part and its prime-to-`N` part

Every `c ≥ 1` is uniquely `c = a b` with `a` `N`-smooth and `gcd(b, N) = 1`, namely
`a = gcd(c, N^c)`. Since `β_m` is multiplicative, `betaDvd N m c = [N ∣ c] β_m(c)` is the Dirichlet
convolution of its `N`-part `betaSmoothPart N m a = [a N-smooth, N ∣ a] β_m(a)` and its prime-to-`N`
part `betaCoprimePart N m b = [gcd(b, N) = 1] β_m(b)`. With the bound `|β_m(c)| ≤ c²`, all three
series converge absolutely for `Re w > 3`, and `L(betaDvd) = L(betaSmoothPart) L(betaCoprimePart)`
there.

## Main results

* `IsSmooth`, `gcd_pow_eq_of_smooth`, `smooth_gcd_pow`, `coprime_div_gcd_pow`: the
  decomposition `c = gcd(c, N^c) · (c / gcd(c, N^c))`.
* `betaDvd_eq_convolution`: `betaDvd = betaSmoothPart ⍟ betaCoprimePart`.
* `norm_beta_le`: `‖β_m(c)‖ ≤ c²`.
* `LSeries_betaDvd`: `L(betaDvd, w) = L(betaSmoothPart, w) L(betaCoprimePart, w)` for `Re w > 3`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped LSeries.notation ArithmeticFunction.Moebius

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- `a` is `N`-smooth: every prime factor of `a` divides `N`. -/
def IsSmooth (N a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p ∣ N

open Classical in
/-- `[N ∣ c] β_m(c)`. -/
def betaDvd (N : ℕ) (m : ℤ) (c : ℕ) : ℂ := if (N : ℤ) ∣ c then (beta m c : ℂ) else 0

open Classical in
/-- The `N`-part `[a N-smooth, N ∣ a] β_m(a)`. -/
def betaSmoothPart (N : ℕ) (m : ℤ) (a : ℕ) : ℂ := if IsSmooth N a ∧ N ∣ a then (beta m a : ℂ) else 0

open Classical in
/-- The prime-to-`N` part `[(b, N) = 1] β_m(b)`. -/
def betaCoprimePart (N : ℕ) (m : ℤ) (b : ℕ) : ℂ := if Nat.Coprime b N then (beta m b : ℂ) else 0

theorem smooth_dvd_pow {N a : ℕ} (hN : N ≠ 0) (ha : a ≠ 0) (hs : IsSmooth N a) : a ∣ N ^ a := by
  rw [← Nat.factorization_le_iff_dvd ha (pow_ne_zero _ hN)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hpa : p ∣ a
  · by_cases hp : p.Prime
    · have hpN : 1 ≤ N.factorization p :=
        (hp.dvd_iff_one_le_factorization hN).mp (hs p hp hpa)
      have hlt : a.factorization p < a := Nat.factorization_lt p ha
      nlinarith
    · simp [Nat.factorization_eq_zero_of_not_prime a hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpa]

theorem gcd_pow_eq_of_smooth {N a b : ℕ} (hN : N ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : IsSmooth N a) (hcop : Nat.Coprime b N) :
    Nat.gcd (a * b) (N ^ (a * b)) = a := by
  have hab : Nat.Coprime a b := by
    apply Nat.coprime_of_dvd'
    intro k hk hka hkb
    have := Nat.dvd_gcd hkb (hs k hk hka)
    rwa [hcop.gcd_eq_one] at this
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ hab]
  have h1 : Nat.gcd (N ^ (a * b)) a = a := by
    apply Nat.gcd_eq_right
    exact (smooth_dvd_pow hN ha hs).trans (pow_dvd_pow N (Nat.le_mul_of_pos_right a
      (Nat.pos_of_ne_zero hb)))
  have h2 : Nat.gcd (N ^ (a * b)) b = 1 := by
    rw [Nat.gcd_comm]; exact (hcop.pow_right _)
  rw [h1, h2, mul_one]

theorem smooth_gcd_pow {N c : ℕ} : IsSmooth N (Nat.gcd c (N ^ c)) := by
  intro p hp hpd
  exact hp.dvd_of_dvd_pow (hpd.trans (Nat.gcd_dvd_right c _))

theorem coprime_div_gcd_pow {N c : ℕ} (hN : N ≠ 0) (hc : c ≠ 0) :
    Nat.Coprime (c / Nat.gcd c (N ^ c)) N := by
  set a := Nat.gcd c (N ^ c)
  have ha : a ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  have hac : a ∣ c := Nat.gcd_dvd_left c _
  have hb : c / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hac)
    (Nat.pos_of_ne_zero ha)).ne'
  apply Nat.coprime_of_dvd'
  intro k hk hkb hkN
  exfalso
  have hfa : a.factorization k = c.factorization k := by
    rw [Nat.factorization_gcd hc (pow_ne_zero _ hN), Finsupp.inf_apply, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    have hpN : 1 ≤ N.factorization k := (hk.dvd_iff_one_le_factorization hN).mp hkN
    have hlt : c.factorization k < c := Nat.factorization_lt k hc
    apply min_eq_left; nlinarith
  have hfb : (c / a).factorization k = 0 := by
    rw [Nat.factorization_div hac, Finsupp.tsub_apply, hfa, tsub_self]
  have := (hk.dvd_iff_one_le_factorization hb).mp hkb
  omega

theorem betaDvd_eq_convolution {N : ℕ} (hN0 : N ≠ 0) (m : ℤ) {c : ℕ} (hc : c ≠ 0) :
    betaDvd N m c = (betaSmoothPart N m ⍟ betaCoprimePart N m) c := by
  rw [LSeries.convolution_def]
  dsimp only
  set a0 := Nat.gcd c (N ^ c)
  set b0 := c / a0
  have ha0 : a0 ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  have hac : a0 ∣ c := Nat.gcd_dvd_left c _
  have hab0 : a0 * b0 = c := Nat.mul_div_cancel' hac
  have hb0 : b0 ≠ 0 := by
    intro h; rw [h, mul_zero] at hab0; exact hc hab0.symm
  have hs0 : IsSmooth N a0 := smooth_gcd_pow
  have hcop0 : Nat.Coprime b0 N := coprime_div_gcd_pow hN0 hc
  have hmem : (a0, b0) ∈ c.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]; exact ⟨hab0, hc⟩
  rw [Finset.sum_eq_single (a0, b0)]
  · simp only [betaSmoothPart, betaCoprimePart, hs0, true_and]
    have hNc : (N : ℤ) ∣ c ↔ N ∣ a0 := by
      rw [Int.natCast_dvd_natCast, ← hab0]
      exact ⟨fun h => hcop0.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩
    have hcopab : Nat.Coprime a0 b0 := by
      apply Nat.coprime_of_dvd'
      intro k hk hka hkb
      have := Nat.dvd_gcd hkb (hs0 k hk hka)
      rwa [hcop0.gcd_eq_one] at this
    rw [betaDvd, ← hab0, (beta_isMultiplicative m).map_mul_of_coprime hcopab, hab0]
    by_cases h : N ∣ a0
    · rw [ite_eq_left (hNc.mpr h), ite_eq_left h, ite_eq_left hcop0]; push_cast; ring
    · rw [ite_eq_right (fun h' => h (hNc.mp h')), ite_eq_right h, zero_mul]
  · intro x hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    by_cases hg : IsSmooth N x.1 ∧ N ∣ x.1
    · by_cases hh : Nat.Coprime x.2 N
      · exfalso
        apply hne
        have hx1 : x.1 ≠ 0 := by intro h; rw [h, zero_mul] at hx; exact hc hx.1.symm
        have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hx; exact hc hx.1.symm
        have h1 : x.1 = a0 := by
          rw [← gcd_pow_eq_of_smooth hN0 hx1 hx2 hg.1 hh, hx.1]
        ext
        · exact h1
        · rw [show b0 = c / a0 from rfl, ← hx.1, h1.symm, Nat.mul_div_cancel_left _
            (Nat.pos_of_ne_zero hx1)]
      · simp [betaCoprimePart, hh]
    · simp [betaSmoothPart, hg]
  · intro h; exact absurd hmem h

/-! ### Bounds and summability -/

theorem rootCountFn_le (m : ℤ) (d : ℕ) : rootCountFn m d ≤ d := by
  rw [rootCountFn]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range d).le

theorem abs_beta_le (m : ℤ) (c : ℕ) : |beta m c| ≤ (c : ℤ) ^ 2 := by
  rw [beta_apply_eq_sum]
  calc |∑ e ∈ c.divisors, (μ e : ℤ) * (rootCountFn m (c / e) : ℤ)|
      ≤ ∑ e ∈ c.divisors, |(μ e : ℤ) * (rootCountFn m (c / e) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ c.divisors, (c : ℤ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        rw [abs_mul]
        have h1 : |(μ e : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        have h2 : |(rootCountFn m (c / e) : ℤ)| ≤ c := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (rootCountFn_le m _).trans (Nat.div_le_self c e)
        calc |(μ e : ℤ)| * |(rootCountFn m (c / e) : ℤ)| ≤ 1 * c :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = c := one_mul _
    _ = (c.divisors.card : ℤ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c : ℤ) * c := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self c
    _ = (c : ℤ) ^ 2 := by ring

theorem norm_beta_le (m : ℤ) (c : ℕ) : ‖(beta m c : ℂ)‖ ≤ (c : ℝ) ^ 2 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_beta_le m c

theorem lseriesSummable_of_le_beta {f : ℕ → ℂ} (m : ℤ) (hf : ∀ c, ‖f c‖ ≤ ‖(beta m c : ℂ)‖)
    {w : ℂ} (hw : 3 < w.re) : LSeriesSummable f w := by
  refine LSeriesSummable_of_le_const_mul_rpow hw ⟨1, fun n _ => ?_⟩
  rw [one_mul, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact (hf n).trans (norm_beta_le m n)

theorem norm_betaDvd_le (N : ℕ) (m : ℤ) (c : ℕ) : ‖betaDvd N m c‖ ≤ ‖(beta m c : ℂ)‖ := by
  unfold betaDvd; split_ifs <;> simp

theorem norm_betaSmoothPart_le (N : ℕ) (m : ℤ) (c : ℕ) : ‖betaSmoothPart N m c‖ ≤
    ‖(beta m c : ℂ)‖ := by
  unfold betaSmoothPart; split_ifs <;> simp

theorem norm_betaCoprimePart_le (N : ℕ) (m : ℤ) (c : ℕ) : ‖betaCoprimePart N m c‖ ≤
    ‖(beta m c : ℂ)‖ := by
  unfold betaCoprimePart; split_ifs <;> simp

/-- `L(betaDvd) = L(betaSmoothPart) L(hN)` for `Re w > 3`. -/
theorem LSeries_betaDvd {N : ℕ} (hN0 : N ≠ 0) (m : ℤ) {w : ℂ} (hw : 3 < w.re) :
    LSeries (betaDvd N m) w = LSeries (betaSmoothPart N m) w * LSeries (betaCoprimePart N m) w := by
  rw [← LSeries_convolution' (lseriesSummable_of_le_beta m (norm_betaSmoothPart_le N m) hw)
    (lseriesSummable_of_le_beta m (norm_betaCoprimePart_le N m) hw)]
  exact LSeries_congr (fun hc => betaDvd_eq_convolution hN0 m hc) w


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
