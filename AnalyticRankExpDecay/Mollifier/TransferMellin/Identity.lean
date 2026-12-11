module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.LocalMasses
import AnalyticRankExpDecay.Mollifier.OddPoisson
import AnalyticRankExpDecay.Mollifier.ProductParametrization
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.Mollifier.TransferMellin.Shells
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import Mathlib.Tactic.Lemma

/-!
# The transfer Mellin identity

Let `D ≥ e^16`, `U, N ≥ 1`, `H₀, R ∈ {2^j}`, let `w` be supported on positive `v ≤ U²`
coprime to `P_g`, and let `H₁, H₂ ∈ C_c^∞` be supported in `[1/2, 2N]`, `F ∈ C_c^∞`. Then the
transfer block `ℬ_{H₀,R}(D; w, H₁, H₂, F)` equals the transfer Mellin expression
`ℐ₁(D, U, N, H₀, R; w, H₁, H₂, F)`.

The proof reindexes the block: the pairs `(n₁, n₂)` are parametrized by squareparts
(`ProductParametrizationData`), the Gauss sum `G_k(v n₁ n₂)` is collapsed at the modulus `m b²`
(`quadraticGauss_mul_sq_eq`), and the frequencies `k = d₀ ε t` are regrouped, so that each block
summand becomes the sum over `(ε, t)` of the `r`-terms of
`AnalyticRankExpDecay.Mollifier.TransferMellin.Shells`.

## Main results

* `transferNonzeroBlock_eq_transferMellinExpression`: `ℬ_{H₀,R} = ℐ₁`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Reindexing the block -/


private lemma neg_one_zpow_d₀ {d₀ t : ℕ} (hd₀ : Odd d₀) {eps : ℤ} (heps : eps = 1 ∨ eps = -1) :
    (-1 : ℂ) ^ ((d₀ : ℤ) * eps * (t : ℤ)) = (-1 : ℂ) ^ t := by
  rcases Nat.even_or_odd t with ht | ht
  · rw [Even.neg_one_pow ht, Even.neg_one_zpow]
    exact ((Int.even_natCast t).mpr ht).mul_left _
  · rw [Odd.neg_one_pow ht, Odd.neg_one_zpow]
    have h1 : Odd (d₀ : ℤ) := (Int.odd_natCast d₀).mpr hd₀
    have h2 : Odd eps := by rcases heps with rfl | rfl <;> decide
    exact (h1.mul h2).mul ((Int.odd_natCast t).mpr ht)

/-- The block summand at a parametrized pair is the sum over `ε, t` of `r`-terms. -/
private lemma transferBlockSummand_param_eq (g : HolomorphicNewform)
    (D N H0 R : ℝ) (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hD : Real.exp 16 ≤ D) (hH₀ : ∃ j : ℕ, H0 = 2 ^ j) (hR : ∃ j : ℕ, R = 2 ^ j)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (v b d e1 : ℕ) (hv : 1 ≤ v) (hvP : Nat.Coprime v (badProduct g)) (hb : 1 ≤ b)
    (hbP : Nat.Coprime b (badProduct g)) (hd : d ∈ (natRadical b).divisors)
    (hvd : v ∣ outsideSquarepartRadical v b * d * b ^ 2)
        (he1 : e1 ∈ (transferIndexJ v b d).divisors)
    (r : ℕ × ℕ) (hr : r ∈ transferPairSet g N v b d e1) :
    ((D / 2 : ℝ) : ℂ) *
        (w v * transferBlockSummand g D H0 R H1 H2 F v (e1 * r.1)
          (transferIndexJ v b d / e1 * r.2)) =
      ∑ eps ∈ ({1, -1} : Finset ℤ), ∑ t ∈ Finset.Icc 1 (transferRangeT D H0 R b d),
        transferPairTerm g D H0 R w H1 H2 F v b d e1 eps t r := by
  classical
  obtain ⟨r1, r2⟩ := r
  have hr' := hr
  simp only [transferPairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hr'
  obtain ⟨⟨⟨hr1, -⟩, ⟨hr2, -⟩⟩, -, -, hsqn, hcopn, -, hcopP⟩ := hr'
  simp only
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hH0pos : 0 < H0 := by obtain ⟨j, rfl⟩ := hH₀; positivity
  have hdd : d ∣ natRadical b := Nat.dvd_of_mem_divisors hd
  have hrad0 : natRadical b ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdd (Nat.pos_of_ne_zero hrad0)
  have hJ0 : transferIndexJ v b d ≠ 0 := (Nat.mem_divisors.mp he1).2
  have he1J : e1 ∣ transferIndexJ v b d := Nat.dvd_of_mem_divisors he1
  have he1pos : 1 ≤ e1 := Nat.pos_of_dvd_of_pos he1J (Nat.pos_of_ne_zero hJ0)
  have he12 : e1 * (transferIndexJ v b d / e1) = transferIndexJ v b d := Nat.mul_div_cancel' he1J
  have he2pos : 1 ≤ transferIndexJ v b d / e1 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) he1J) he1pos
  have hvJ : v * transferIndexJ v b d = outsideSquarepartRadical v b * d * b ^ 2 :=
    Nat.mul_div_cancel' hvd
  have hc1 : 1 ≤ natRadical b / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hrad0) hdd) hd1
  have hcb : natRadical b / d ∣ b := (Nat.div_dvd_of_dvd hdd).trans (natRadical_dvd b)
  have hcb2 : natRadical b / d ∣ b ^ 2 := hcb.trans (dvd_pow_self b two_ne_zero)
  have hcd₀ : natRadical b / d * (b ^ 2 / (natRadical b / d)) = b ^ 2 :=
    Nat.mul_div_cancel' hcb2
  have h2P : 2 ∣ badProduct g := by
    unfold badProduct; exact Finset.dvd_prod_of_mem _ (g.two_mem_badPrimes)
  have hodd_of_cop : ∀ x, Nat.Coprime x (badProduct g) → Odd x := fun x hx => by
    rw [Nat.odd_iff]; by_contra h
    have h2x : 2 ∣ x := by omega
    have := Nat.Coprime.coprime_dvd_left h2x hx
    exact absurd (Nat.Coprime.coprime_dvd_right h2P this) (by norm_num)
  have hbodd := hodd_of_cop b hbP
  have hn_b : Nat.Coprime (r1 * r2) b :=
    Nat.Coprime.coprime_dvd_right (Dvd.intro_left (2 * v) rfl) hcopn
  have hn_v : Nat.Coprime (r1 * r2) v :=
    Nat.Coprime.coprime_dvd_right (Dvd.intro (2 * b) (by ring)) hcopn
  have hA_n : Nat.Coprime (outsideSquarepartRadical v b * d) (r1 * r2) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hvb := prime_dvd_mul_of_dvd_outsideSquarepartRadical hp hdd
        (dvd_mul_of_dvd_left h1 (b ^ 2))
    rcases (Nat.Prime.dvd_mul hp).mp hvb with h | h
    · have := Nat.dvd_gcd h2 h; rw [hn_v] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have := Nat.dvd_gcd h2 h; rw [hn_b] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hsqd : Squarefree d := (squarefree_natRadical b).squarefree_of_dvd hdd
  have ha0d : Nat.Coprime (outsideSquarepartRadical v b) d :=
    Nat.Coprime.coprime_dvd_right (hdd.trans (natRadical_dvd b))
        (coprime_outsideSquarepartRadical v b)
  have hsqA : Squarefree (outsideSquarepartRadical v b * d) :=
    Nat.squarefree_mul_iff.mpr ⟨ha0d, squarefree_outsideSquarepartRadical v b, hsqd⟩
  have hsqm : Squarefree (outsideSquarepartRadical v b * d * (r1 * r2)) :=
    Nat.squarefree_mul_iff.mpr ⟨hA_n, hsqA, hsqn⟩
  have hℓ : v * (e1 * r1) * (transferIndexJ v b d / e1 * r2) =
      outsideSquarepartRadical v b * d * (r1 * r2) * b ^ 2 := by
    calc v * (e1 * r1) * (transferIndexJ v b d / e1 * r2) = v * (e1 * (transferIndexJ v b d / e1)) *
        (r1 * r2) := by
          ring
      _ = _ := by rw [he12, hvJ]; ring
  have hℓodd : Odd (outsideSquarepartRadical v b * d * (r1 * r2) * b ^ 2) := by
    rw [← hℓ]; apply hodd_of_cop
    have : v * (e1 * r1) * (transferIndexJ v b d / e1 * r2) = v *
        (e1 * r1 * (transferIndexJ v b d / e1 * r2)) := by
      ring
    rw [this]; exact Nat.coprime_mul_iff_left.mpr ⟨hvP, hcopP⟩
  have hcg : natRadical b / d = natRadical b /
      Nat.gcd (natRadical b) (outsideSquarepartRadical v b * d * (r1 * r2)) := by
    have hnr : natRadical b = natRadical b := rfl
    rw [hnr]
    congr 1
    have hcop2 : Nat.Coprime (outsideSquarepartRadical v b * (r1 * r2)) (natRadical b) :=
      Nat.Coprime.coprime_dvd_right (natRadical_dvd b)
        (Nat.coprime_mul_iff_left.mpr ⟨coprime_outsideSquarepartRadical v b, hn_b⟩)
    rw [show outsideSquarepartRadical v b * d * (r1 * r2) =
        d * (outsideSquarepartRadical v b * (r1 * r2)) by ring,
      Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel d hcop2, Nat.gcd_eq_left hdd]
  have hG := quadraticGauss_mul_sq_eq (outsideSquarepartRadical v b * d * (r1 * r2)) b hsqm
    hℓodd (natRadical b / d) (b ^ 2 / (natRadical b / d)) hcg rfl
  have hd₀1 : 1 ≤ b ^ 2 / (natRadical b / d) := by
    rcases Nat.eq_zero_or_pos (b ^ 2 / (natRadical b / d)) with h | h
    · rw [h, mul_zero] at hcd₀
      have : 0 < b ^ 2 := by positivity
      omega
    · exact h
  have hJdef : outsideSquarepartRadical v b * d * b ^ 2 / v = transferIndexJ v b d := rfl
  unfold transferBlockSummand transferPairTerm
  simp only []
  rw [hJdef, hℓ]
  set c := natRadical b / d with hcdef
  set d₀ := b ^ 2 / c with hd₀def
  set A := outsideSquarepartRadical v b * d with hAdef
  set n := r1 * r2 with hndef
  set e2 := transferIndexJ v b d / e1 with he2def
  set T := transferRangeT D H0 R b d with hTdef
  have hℓpos : (0 : ℝ) < ((A * n * b ^ 2 : ℕ) : ℝ) := by
    have : 0 < A * n * b ^ 2 := Odd.pos hℓodd
    exact_mod_cast this
  set Gc : ℂ := ((liCutoff (((A * n * b ^ 2 : ℕ) : ℝ) / H0) : ℝ) : ℂ) with hGcdef
  set fk : ℤ → ℂ := fun k => if k = 0 then 0 else
      (-1 : ℂ) ^ k * quadraticGauss k (A * n * b ^ 2) / ((A * n * b ^ 2 : ℕ) : ℂ) *
        arithmeticFourierShell F R ((k : ℝ) * D / (2 * ((A * n * b ^ 2 : ℕ) : ℝ))) with hfkdef
  have hsum : Gc * ∑' k, fk k = ∑ eps ∈ ({1, -1} : Finset ℤ), ∑ t ∈ Finset.Icc 1 T,
      Gc * fk ((d₀ : ℤ) * eps * t) := by
    rw [← tsum_mul_left]
    apply tsum_int_eq_sum_sign_mul (fun k => Gc * fk k) d₀ T hd₀1
    intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; simp [fk] at hk
    have hGk : quadraticGauss k (A * n * b ^ 2) ≠ 0 := by
      intro h; apply hk; simp [fk, hk0, h]
    have hdvd : (d₀ : ℤ) ∣ k := by
      by_contra h; exact hGk ((hG k).2 h)
    obtain ⟨j, rfl⟩ := hdvd
    have hj0 : j ≠ 0 := by rintro rfl; simp at hk0
    have hjt : (j : ℝ) = ((if 0 < j then 1 else -1 : ℤ) : ℝ) * (j.natAbs : ℝ) := by
      have habs : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [habs]
      split_ifs with hj
      · have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
        rw [abs_of_pos hjpos]; push_cast; ring
      · have hjneg : (j : ℝ) < 0 := by exact_mod_cast (show j < 0 by omega)
        rw [abs_of_neg hjneg]; push_cast; ring
    refine ⟨if 0 < j then 1 else -1, by split_ifs <;> simp, j.natAbs, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨Int.natAbs_pos.mpr hj0, ?_⟩
      by_contra hT
      push Not at hT
      apply hk
      have hlarge : 8 * R * (c : ℝ) * H0 / ((b : ℝ) ^ 2 * D) < (j.natAbs : ℝ) := by
        have := (Nat.floor_lt (by
          have hRpos : 0 < R := by obtain ⟨j, rfl⟩ := hR; positivity
          have : (0 : ℝ) < c := by exact_mod_cast hc1
          positivity)).mp hT
        exact this
      have hz := shellProfile_eq_zero_of_large hF hFc hD0 hH0pos hR hc1 hb
        (Int.natAbs_pos.mpr hj0) (if 0 < j then 1 else -1) (by split_ifs <;> simp) hlarge
        (div_pos hℓpos hH0pos)
      have harg : ((((d₀ : ℤ) * j : ℤ) : ℝ)) * D / (2 * ((A * n * b ^ 2 : ℕ) : ℝ)) =
          (((if 0 < j then 1 else -1 : ℤ)) : ℝ) * ((j.natAbs : ℝ) * (b : ℝ) ^ 2 * D /
            (2 * (c : ℝ) * H0)) / (((A * n * b ^ 2 : ℕ) : ℝ) / H0) := by
        push_cast
        exact shell_argument_eq (j : ℝ) _ _ (by exact_mod_cast hjt) hH0pos (by exact_mod_cast hℓpos)
          (by exact_mod_cast hc1) (by exact_mod_cast hcd₀)
      simp only [fk, ite_eq_right hk0]
      rw [harg]
      calc Gc * ((-1 : ℂ) ^ ((d₀ : ℤ) * j) * quadraticGauss ((d₀ : ℤ) * j) (A * n * b ^ 2) /
            ((A * n * b ^ 2 : ℕ) : ℂ) * arithmeticFourierShell F R _)
          = ((-1 : ℂ) ^ ((d₀ : ℤ) * j) * quadraticGauss ((d₀ : ℤ) * j) (A * n * b ^ 2) /
            ((A * n * b ^ 2 : ℕ) : ℂ)) * (Gc * arithmeticFourierShell F R _) := by ring
        _ = 0 := by rw [hGcdef, hz, mul_zero]
    · split_ifs with hj
      · rw [show ((j.natAbs : ℕ) : ℤ) = j from Int.natAbs_of_nonneg hj.le]; ring
      · rw [show ((j.natAbs : ℕ) : ℤ) = -j from Int.ofNat_natAbs_of_nonpos (by omega)]; ring
  rw [mul_assoc _ Gc (∑' k, fk k), hsum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun eps heps => Finset.sum_congr rfl (fun t ht => ?_))
  have heps' : eps = 1 ∨ eps = -1 := by simpa using heps
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have heps0 : eps ≠ 0 := by rcases heps' with rfl | rfl <;> norm_num
  have hk0 : (d₀ : ℤ) * eps * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast (show d₀ ≠ 0 by omega)) heps0)
      (by exact_mod_cast (show t ≠ 0 by omega))
  have hbodd2 : Odd (c * d₀) := by rw [hcd₀]; exact hbodd.pow
  have hd₀odd : Odd d₀ := (Nat.odd_mul.mp hbodd2).2
  have hcodd : Odd c := (Nat.odd_mul.mp hbodd2).1
  have hAn_odd : Odd (A * n) := (Nat.odd_mul.mp hℓodd).1
  have hAodd : Odd A := (Nat.odd_mul.mp hAn_odd).1
  have hnodd : Odd n := (Nat.odd_mul.mp hAn_odd).2
  have hA0 : A ≠ 0 := by rintro h; rw [h] at hAodd; exact absurd hAodd (by decide)
  have hn0 : n ≠ 0 := by rintro h; rw [h] at hnodd; exact absurd hnodd (by decide)
  -- Gauss sum
  have hGt := (hG ((d₀ : ℤ) * eps * t)).1 (eps * t) (by ring)
  have hnat : (eps * (t : ℤ)).natAbs = t := by rcases heps' with rfl | rfl <;> simp
  rw [hnat] at hGt
  simp only [fk, ite_eq_right hk0]
  rw [hGt, neg_one_zpow_d₀ hd₀odd heps']
  -- Hecke multiplicativity
  have hcopJn : ∀ x, x ∣ transferIndexJ v b d → ∀ y, y ∣ n → Nat.Coprime x y := by
    intro x hx y hy
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hvb := prime_dvd_mul_of_dvd_outsideSquarepartRadical hp hdd
        ((h1.trans hx).trans (Nat.div_dvd_of_dvd hvd))
    rcases (Nat.Prime.dvd_mul hp).mp hvb with h | h
    · have := Nat.dvd_gcd (h2.trans hy) h; rw [hn_v] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have := Nat.dvd_gcd (h2.trans hy) h; rw [hn_b] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  rw [normalizedHeckeCoeff_mul_of_coprime g he1pos hr1 (hcopJn e1 he1J r1 (Dvd.intro r2 rfl)),
    normalizedHeckeCoeff_mul_of_coprime g he2pos hr2
        (hcopJn e2 (Nat.div_dvd_of_dvd he1J) r2 (Dvd.intro_left r1 rfl))]
  -- squarefree part of `ε c t`
  set rr := squareRootOfSquarePart (eps * (c : ℤ) * t) with hrrdef
  have hm0 : eps * (c : ℤ) * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero heps0 (by exact_mod_cast (show c ≠ 0 by omega)))
      (by exact_mod_cast (show t ≠ 0 by omega))
  obtain ⟨hkr, hk1sq⟩ := (⟨(div_sq_squareRootOfSquarePart_mul (eps * (c : ℤ) * t)).symm,
    squarefree_div_sq_squareRootOfSquarePart hm0⟩ : _ ∧ _)
  set k1 := eps * (c : ℤ) * t / (rr : ℤ) ^ 2 with hk1def
  have hk10 : k1 ≠ 0 := by
    intro h; rw [h, zero_mul] at hkr; exact hm0 hkr
  have hrrpos : 0 < rr := squareRootOfSquarePart_pos _
  -- the Jacobi factor
  obtain ⟨q, hq⟩ := hcb
  have hcpos : 0 < c := by omega
  have hbq : b / c = q := by rw [hq, Nat.mul_div_cancel_left q hcpos]
  have hd₀q : d₀ = c * q ^ 2 := by
    rw [hd₀def, hq, show (c * q) ^ 2 = c * (c * q ^ 2) by ring, Nat.mul_div_cancel_left _ hcpos]
  have hprim := quadraticCharacter_primitive_frequency b c t rr hb hcpos hbodd
    ⟨q, hq⟩ eps k1 hkr (((b ^ 2 / c : ℕ) : ℤ) * eps * t) rfl n hnodd
  have hqn : Nat.Coprime q n := by
    rw [← hbq]
    exact (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd ⟨q, hq⟩) hn_b).symm
  have hsq1 : jacobiSym ((q : ℤ) ^ 2) n = 1 := by
    rw [pow_two, jacobiSym.mul_left, ← pow_two]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hqn)
  have hkq : ((b ^ 2 / c : ℕ) : ℤ) * eps * t = (eps * (c : ℤ) * t) * (q : ℤ) ^ 2 := by
    rw [← hd₀def, hd₀q]; push_cast; ring
  have hJn : ((jacobiSym (eps * (c : ℤ) * t) n : ℤ) : ℂ) =
      quadraticCharacter (frequencyDiscriminant k1) (n : ℤ) *
        (if Nat.Coprime n (b / c * rr) then 1 else 0) := by
    rw [← hprim, quadraticCharacter_natCast_eq_jacobiSym _ hnodd, hkq,
      jacobiSym.mul_left (eps * (c : ℤ) * t) ((q : ℤ) ^ 2) n, hsq1, mul_one]
  have hcop_iff : Nat.Coprime n (b / c * rr) ↔ Nat.Coprime n rr := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by rw [hbq]; exact hqn.symm, h⟩
  have : NeZero A := ⟨hA0⟩
  have : NeZero n := ⟨hn0⟩
  have hJac : ((jacobiSym (c : ℤ) (A * n) : ℤ) : ℂ) * ((jacobiSym (eps * t) (A * n) : ℤ) : ℂ) =
      quadraticCharacter (eps * (c : ℤ) * t) (A : ℤ) *
        (quadraticCharacter (frequencyDiscriminant k1) (r1 : ℤ) *
          quadraticCharacter (frequencyDiscriminant k1) (r2 : ℤ) *
          (if Nat.Coprime n rr then 1 else 0)) := by
    rw [← Int.cast_mul, ← jacobiSym.mul_left, show (c : ℤ) * (eps * t) = eps * c * t by ring,
      jacobiSym.mul_right, Int.cast_mul, hJn, quadraticCharacter_natCast_eq_jacobiSym _ hAodd,
      quadraticCharacter_natCast_mul _ (by omega : r1 ≠ 0) (by omega : r2 ≠ 0)]
    simp only [hcop_iff]
  have hvbr0 : v * b * rr ≠ 0 := by positivity
  have hnP : Nat.Coprime n (badProduct g) :=
    Nat.Coprime.coprime_dvd_left ⟨e1 * e2, by rw [hndef]; ring⟩ hcopP
  have hcond : (1 ≤ r1 ∧ 1 ≤ r2 ∧ Squarefree n ∧
      n.Coprime (∏ p ∈ (badPrimes g ∪ (v * b * rr).primeFactors).filter Nat.Prime, p)) ↔
      Nat.Coprime n rr := by
    constructor
    · rintro ⟨-, -, -, h⟩
      exact coprime_of_coprime_prod_primes h (fun p hp hpd => Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpd _, hvbr0⟩))
    · intro h
      refine ⟨hr1, hr2, hsqn, ?_⟩
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hpS with hpB | hpF
      · exact Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ hpB) hnP
      · have hpd := Nat.dvd_of_mem_primeFactors hpF
        rcases (Nat.Prime.dvd_mul hpp).mp hpd with h1 | h1
        · rcases (Nat.Prime.dvd_mul hpp).mp h1 with h2 | h2
          · exact Nat.Coprime.coprime_dvd_right h2 hn_v
          · exact Nat.Coprime.coprime_dvd_right h2 hn_b
        · exact Nat.Coprime.coprime_dvd_right h1 h
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
  have hAR : (0 : ℝ) < A := by exact_mod_cast Nat.pos_of_ne_zero hA0
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hJR : (0 : ℝ) < transferIndexJ v b d := by exact_mod_cast Nat.pos_of_ne_zero hJ0
  have hcd₀R : (c : ℝ) * (d₀ : ℝ) = (b : ℝ) ^ 2 := by exact_mod_cast hcd₀
  have hx1 : (n : ℝ) / (H0 / ((A : ℝ) * (b : ℝ) ^ 2)) = ((A * n * b ^ 2 : ℕ) : ℝ) / H0 := by
    push_cast; field_simp
  have hx2 : (eps : ℝ) * ((t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0)) /
      ((n : ℝ) / (H0 / ((A : ℝ) * (b : ℝ) ^ 2))) =
      (((d₀ : ℤ) * eps * t : ℤ) : ℝ) * D / (2 * ((A * n * b ^ 2 : ℕ) : ℝ)) := by
    rw [hx1]; push_cast; rw [← hcd₀R]; field_simp
  have hsqN : (e1 * r1) * (e2 * r2) = transferIndexJ v b d * n := by rw [hndef, ← he12]; ring
  have hsqR : ((e1 * r1 : ℕ) : ℝ) * ((e2 * r2 : ℕ) : ℝ) = (transferIndexJ v b d : ℝ) * (n : ℝ) := by
    exact_mod_cast hsqN
  rw [hx2, hx1, ← hGcdef, hsqR,
    mul_assoc ((d₀ : ℂ) * ((Real.sqrt ((A * n : ℕ) : ℝ) : ℝ) : ℂ)), hJac]
  have keyR := block_scalar_identity (D := D) hAR hJR hnR hbR hcR hcd₀R
  by_cases hco : Nat.Coprime n rr
  · rw [ite_eq_left (hcond.mpr hco), ite_eq_left hco, mul_one]
    push_cast
    have keyC := congrArg (fun x : ℝ => (x : ℂ)) keyR
    push_cast at keyC
    linear_combination (w v * (normalizedHeckeCoeff g e1 : ℂ) * (normalizedHeckeCoeff g r1 : ℂ) *
      (normalizedHeckeCoeff g e2 : ℂ) * (normalizedHeckeCoeff g r2 : ℂ) *
      H1 ((e1 : ℝ) * (r1 : ℝ)) * (starRingEnd ℂ) (H2 ((e2 : ℝ) * (r2 : ℝ))) * Gc * (-1 : ℂ) ^ t *
      quadraticCharacter (eps * (c : ℤ) * t) (A : ℤ) *
      quadraticCharacter (frequencyDiscriminant k1) (r1 : ℤ) *
      quadraticCharacter (frequencyDiscriminant k1) (r2 : ℤ) *
      (squarefreeRamanujanFactor c t : ℂ) *
      arithmeticFourierShell F R ((d₀ : ℝ) * (eps : ℝ) * (t : ℝ) * D /
        (2 * ((A : ℝ) * (n : ℝ) * (b : ℝ) ^ 2)))) * keyC
  · rw [ite_eq_right (fun h => hco (hcond.mp h)), ite_eq_right hco]
    simp

/-- Uniqueness of the square part: `m b² = m' b'²` with `m, m'` squarefree forces `b = b'`. -/
private lemma eq_of_squarefree_mul_sq_eq {m b m' b' : ℕ} (hm : Squarefree m) (hm' : Squarefree m')
    (hb : b ≠ 0) (hb' : b' ≠ 0) (h : m * b ^ 2 = m' * b' ^ 2) : b = b' := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hm0' : m' ≠ 0 := hm'.ne_zero
  apply Nat.eq_of_factorization_eq hb hb'
  intro p
  have h1 := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hm0 (pow_ne_zero 2 hb),
    Nat.factorization_mul hm0' (pow_ne_zero 2 hb'), Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h1
  have e1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hm p
  have e2 := (Nat.squarefree_iff_factorization_le_one hm0').mp hm' p
  omega

/-- The square-part decomposition supplied by parametrization data. -/
private lemma squarefree_and_eq_of_parametrization {v b d e1 e2 r1 r2 : ℕ} (hd : d ∣ natRadical b)
    (hJ : v * (e1 * e2) = outsideSquarepartRadical v b * d * b ^ 2)
    (hsq : Squarefree (r1 * r2)) (hcop : Nat.Coprime (r1 * r2) (2 * v * b)) :
    Squarefree (outsideSquarepartRadical v b * d * (r1 * r2)) ∧
      v * (e1 * r1) * (e2 * r2) = outsideSquarepartRadical v b * d * (r1 * r2) * b ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hsqd : Squarefree d := (squarefree_natRadical b).squarefree_of_dvd hd
    have hcad : Nat.Coprime (outsideSquarepartRadical v b) d :=
      Nat.Coprime.coprime_dvd_right (hd.trans (natRadical_dvd b))
          (coprime_outsideSquarepartRadical v b)
    have hA : Squarefree (outsideSquarepartRadical v b * d) :=
      Nat.squarefree_mul_iff.mpr ⟨hcad, squarefree_outsideSquarepartRadical v b, hsqd⟩
    have hcAr : Nat.Coprime (outsideSquarepartRadical v b * d) (r1 * r2) := by
      apply Nat.coprime_of_dvd
      intro p hp h1 h2
      have hpvb : p ∣ v * b := by
        rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
        · exact dvd_mul_of_dvd_left (prime_dvd_of_dvd_outsideSquarepartRadical hp h).1 b
        · exact dvd_mul_of_dvd_right (prime_dvd_of_dvd_natRadical hp (h.trans hd)) v
      have : p ∣ 2 * v * b := by rw [mul_assoc]; exact dvd_mul_of_dvd_right hpvb 2
      have hg := Nat.dvd_gcd h2 this
      rw [hcop] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    exact Nat.squarefree_mul_iff.mpr ⟨hcAr, hA, hsq⟩
  · calc v * (e1 * r1) * (e2 * r2) = v * (e1 * e2) * (r1 * r2) := by ring
      _ = _ := by rw [hJ]; ring

open Classical in
/-- Reindexing the block's `(n₁, n₂)` sum by the product parametrization. -/
private lemma sum_transferBlockSummand_reindex (g : HolomorphicNewform) (D N H0 R : ℝ)
    (H1 H2 F : ℝ → ℂ)
    (hH₀ : 0 < H0) (v : ℕ) (hv : 1 ≤ v) (hvP : Nat.Coprime v (badProduct g)) :
    ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
        (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
            transferBlockSummand g D H0 R H1 H2 F v n1 n2 =
      ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
            ∑ r ∈ transferPairSet g N v b d e1, transferBlockSummand g D H0 R H1 H2 F v (e1 * r.1)
                (transferIndexJ v b d / e1 * r.2) := by
  classical
  set M := ⌊2 * N⌋₊ with hMdef
  set P := badProduct g with hPdef
  set Y := transferBlockSummand g D H0 R H1 H2 F v with hYdef
  set Bs := (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b P ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1) with hBs
  set T := Bs.sigma (fun b => ((natRadical b).divisors.filter
      (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2)).sigma
        (fun d => (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors.sigma
          (fun e1 => transferPairSet g N v b d e1))) with hT
  have hR : (∑ x ∈ T, Y (x.2.2.1 * x.2.2.2.1) (transferIndexJ v x.1 x.2.1 / x.2.2.1 * x.2.2.2.2)) =
      ∑ b ∈ Bs, ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
            ∑ r ∈ transferPairSet g N v b d e1, Y (e1 * r.1) (transferIndexJ v b d / e1 * r.2) := by
    simp only [T, Finset.sum_sigma]
  have hL : (∑ n1 ∈ Finset.Icc 1 M, ∑ n2 ∈ (Finset.Icc 1 M).filter
        (fun n2 => Nat.Coprime (n1 * n2) P), Y n1 n2) =
      ∑ q ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun q => Nat.Coprime (q.1 * q.2) P),
        Y q.1 q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun n1 _ => ?_)
    rw [Finset.sum_filter]
  rw [hL, ← hR]
  have hvodd : Odd v := odd_of_coprime_badProduct hvP
  have hv0 : 0 < v := hv
  -- data of a tuple
  have hdata : ∀ x ∈ T, Odd x.1 ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ x.1 → v.factorization p ≤ 1) ∧
      1 ≤ x.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ transferIndexJ v x.1 x.2.1 / x.2.2.1 ∧
      ProductParametrizationData v x.1 (x.2.2.1 * x.2.2.2.1)
        (transferIndexJ v x.1 x.2.1 / x.2.2.1 * x.2.2.2.2) x.2.1 x.2.2.1
            (transferIndexJ v x.1 x.2.1 / x.2.2.1)
        x.2.2.2.1 x.2.2.2.2 ∧ x.2.2.2 ∈ transferPairSet g N v x.1 x.2.1 x.2.2.1 := by
    rintro ⟨b, d, e1, r⟩ hx
    simp only [T, Finset.mem_sigma] at hx
    obtain ⟨hb, hd, he1, hr⟩ := hx
    obtain ⟨hbI, -, hbP, hvb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdd, hvd⟩ := Finset.mem_filter.mp hd
    have hJ0 : outsideSquarepartRadical v b * d * b ^ 2 / v ≠ 0 :=
      (Nat.mem_divisors.mp he1).2
    have he1d : e1 ∣ transferIndexJ v b d := (Nat.mem_divisors.mp he1).1
    have he1pos : 1 ≤ e1 := Nat.pos_of_mem_divisors he1
    have he2pos : 1 ≤ transferIndexJ v b d / e1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) he1d) he1pos
    have hrm := Finset.mem_filter.mp hr
    refine ⟨odd_of_coprime_badProduct hbP, hvb, (Finset.mem_Icc.mp hbI).1, he1pos, he2pos,
      ⟨(Nat.mem_divisors.mp hdd).1, hvd, ?_, hrm.2.2.2.1, hrm.2.2.2.2.1, hrm.2.2.2.2.2.1, rfl, rfl⟩,
      hr⟩
    rw [Nat.mul_div_cancel' he1d]
    exact Nat.mul_div_cancel' hvd
  refine (Finset.sum_bij_ne_zero (fun x _ _ => (x.2.2.1 * x.2.2.2.1,
      transferIndexJ v x.1 x.2.1 / x.2.2.1 * x.2.2.2.2)) ?_ ?_ ?_ ?_).symm
  · -- membership
    intro x hx _
    obtain ⟨-, -, -, he1, he2, -, hr⟩ := hdata x hx
    obtain ⟨hrI, h1, h2, -, -, -, hcop⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hrI
    have hr1' := (Finset.mem_Icc.mp hr1).1
    have hr2' := (Finset.mem_Icc.mp hr2).1
    exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he1 hr1', h1⟩,
      Finset.mem_Icc.mpr ⟨Nat.mul_pos he2 hr2', h2⟩⟩, hcop⟩
  · -- injectivity
    rintro ⟨b, d, e1, r⟩ hx _ ⟨b', d', e1', r'⟩ hx' _ heq
    obtain ⟨hbo, hvb, hb1, -, -, hD, hr⟩ := hdata _ hx
    obtain ⟨hbo', hvb', hb1', -, -, hD', -⟩ := hdata _ hx'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hn1, hn2⟩ := heq
    obtain ⟨hsqm, hdec⟩ :=
      squarefree_and_eq_of_parametrization hD.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.1
    obtain ⟨hsqm', hdec'⟩ :=
      squarefree_and_eq_of_parametrization hD'.1 hD'.2.2.1 hD'.2.2.2.1 hD'.2.2.2.2.1
    simp only at hn1 hn2 hdec hdec' hD hD' hr hb1 hb1'
    have hdec2 : v * (e1 * r.1) * (transferIndexJ v b d / e1 * r.2) =
        outsideSquarepartRadical v b' * d' * (r'.1 * r'.2) * b' ^ 2 := by
      rw [hn1, hn2]; exact hdec'
    have hbb : b = b' :=
      eq_of_squarefree_mul_sq_eq hsqm hsqm' (by omega) (by omega) (hdec.symm.trans hdec2)
    subst hbb
    have hcopP := (Finset.mem_filter.mp hr).2.2.2.2.2.2
    have hcopP1 := Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hcopP
    have hcopP2 := Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hcopP
    have hex := (existsUnique_productParametrizationData_iff v b hvodd hbo _ _).mp
      ⟨odd_of_coprime_badProduct hcopP1, odd_of_coprime_badProduct hcopP2,
        _, hsqm, hdec⟩
    rw [← hn1, ← hn2] at hD'
    have hu := hex.unique (y₁ := (d, e1, transferIndexJ v b d / e1, r.1, r.2))
      (y₂ := (d', e1', transferIndexJ v b d' / e1', r'.1, r'.2)) hD hD'
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl, -, h1, h2⟩ := hu
    rcases r with ⟨r1, r2⟩
    rcases r' with ⟨r1', r2'⟩
    simp only at h1 h2
    subst h1; subst h2
    rfl
  · -- surjectivity
    rintro ⟨n1, n2⟩ hq hY
    obtain ⟨hqI, hqP⟩ := Finset.mem_filter.mp hq
    obtain ⟨hn1I, hn2I⟩ := Finset.mem_product.mp hqI
    simp only at hn1I hn2I hqP hY
    have hn1 := Finset.mem_Icc.mp hn1I
    have hn2 := Finset.mem_Icc.mp hn2I
    have hℓpos : 0 < v * n1 * n2 := Nat.mul_pos (Nat.mul_pos hv0 hn1.1) hn2.1
    obtain ⟨m, b, hm0, hb0, hmb, hsqm⟩ := Nat.sq_mul_squarefree_of_pos hℓpos
    -- the cutoff forces `ℓ ≤ 2 H₀`
    have hcut : liCutoff (((v * n1 * n2 : ℕ) : ℝ) / H0) ≠ 0 := by
      intro h0
      apply hY
      simp only [Y, transferBlockSummand, h0, Complex.ofReal_zero, mul_zero, zero_mul]
    have hℓH : ((v * n1 * n2 : ℕ) : ℝ) ≤ 2 * H0 := by
      by_contra hc
      apply hcut
      apply liCutoff_eq_zero_of_notMem
      intro hm
      have := hm.2
      rw [div_le_iff₀ hH₀] at this
      linarith
    have hb2 : b ^ 2 ≤ v * n1 * n2 := by
      rw [← hmb]; exact Nat.le_mul_of_pos_right _ hm0
    have hb2R : ((b : ℝ)) ^ 2 ≤ 2 * H0 := by
      have : ((b ^ 2 : ℕ) : ℝ) ≤ ((v * n1 * n2 : ℕ) : ℝ) := by exact_mod_cast hb2
      push_cast at this ⊢
      push_cast at hℓH
      linarith
    have hbfl : b ≤ ⌊2 * H0⌋₊ := by
      apply Nat.le_floor
      have : (b : ℝ) ≤ (b : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ b := by exact_mod_cast hb0
        nlinarith
      linarith
    have hcopℓ : Nat.Coprime (v * n1 * n2) P := by
      rw [mul_assoc]; exact Nat.coprime_mul_iff_left.mpr ⟨hvP, hqP⟩
    have hbP : Nat.Coprime b P :=
      Nat.Coprime.coprime_dvd_left
          (by rw [← hmb]; exact Dvd.dvd.mul_right (dvd_pow_self b two_ne_zero) m)
        hcopℓ
    have hvb : ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1 := by
      intro p hp hpb
      have hvd : v ∣ m * b ^ 2 := by
        rw [mul_comm, hmb, mul_assoc]; exact dvd_mul_right v _
      have hle := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hvd p
      rw [Nat.factorization_mul hm0.ne' (pow_ne_zero 2 hb0.ne'), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hpb, mul_zero, add_zero] at hle
      exact hle.trans ((Nat.squarefree_iff_factorization_le_one hm0.ne').mp hsqm p)
    have hn1P := Nat.Coprime.coprime_dvd_left (dvd_mul_right n1 n2) hqP
    have hn2P := Nat.Coprime.coprime_dvd_left (dvd_mul_left n2 n1) hqP
    obtain ⟨⟨d, e1, e2, r1, r2⟩, hD, -⟩ := (existsUnique_productParametrizationData_iff v b hvodd
      (odd_of_coprime_badProduct hbP) n1 n2).mp
        ⟨odd_of_coprime_badProduct hn1P, odd_of_coprime_badProduct hn2P, m, hsqm,
          by rw [← hmb]; ring⟩
    obtain ⟨hdd, hvd, hJ, hsq, hcop, hcop12, hn1e, hn2e⟩ := hD
    have hJeq : transferIndexJ v b d = e1 * e2 := by
      unfold transferIndexJ
      rw [← hJ, Nat.mul_div_cancel_left _ hv0]
    have he1pos : 0 < e1 := by
      rcases Nat.eq_zero_or_pos e1 with h | h
      · rw [hn1e, h, zero_mul] at hn1; omega
      · exact h
    have hr1pos : 0 < r1 := by
      rcases Nat.eq_zero_or_pos r1 with h | h
      · rw [hn1e, h, mul_zero] at hn1; omega
      · exact h
    have he2pos : 0 < e2 := by
      rcases Nat.eq_zero_or_pos e2 with h | h
      · rw [hn2e, h, zero_mul] at hn2; omega
      · exact h
    have hr2pos : 0 < r2 := by
      rcases Nat.eq_zero_or_pos r2 with h | h
      · rw [hn2e, h, mul_zero] at hn2; omega
      · exact h
    have he2eq : transferIndexJ v b d / e1 = e2 := by
      rw [hJeq, Nat.mul_div_cancel_left _ he1pos]
    refine ⟨⟨b, d, e1, (r1, r2)⟩, ?_, ?_, ?_⟩
    · simp only [T, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb0, hbfl⟩, hb2R, hbP, hvb⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdd, ?_⟩, hvd⟩, ?_, ?_⟩
      · unfold natRadical
        exact (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)).ne'
      · change e1 ∈ (transferIndexJ v b d).divisors
        rw [hJeq]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.mul_ne_zero he1pos.ne' he2pos.ne'⟩
      · unfold transferPairSet
        rw [he2eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1pos, ?_⟩,
          Finset.mem_Icc.mpr ⟨hr2pos, ?_⟩⟩, ?_, ?_, hsq, hcop, hcop12, ?_⟩
        · calc r1 ≤ e1 * r1 := Nat.le_mul_of_pos_left _ he1pos
            _ = n1 := hn1e.symm
            _ ≤ M := hn1.2
        · calc r2 ≤ e2 * r2 := Nat.le_mul_of_pos_left _ he2pos
            _ = n2 := hn2e.symm
            _ ≤ M := hn2.2
        · simp only; rw [← hn1e]; exact hn1.2
        · simp only; rw [← hn2e]; exact hn2.2
        · simp only; rw [← hn1e, ← hn2e]; exact hqP
    · intro h0
      apply hY
      have : n1 = e1 * r1 ∧ n2 = transferIndexJ v b d / e1 * r2 := ⟨hn1e, by rw [he2eq]; exact hn2e⟩
      simp only at h0
      rw [← this.1, ← this.2] at h0
      exact h0
    · simp only [Prod.mk.injEq]
      exact ⟨hn1e.symm, by rw [he2eq]; exact hn2e.symm⟩
  · intro x _ _; rfl



/-- Let `D ≥ e^16`, `U, N ≥ 1`, `H₀, R ∈ {2^j : j ≥ 0}`; let `w` be supported on positive
`v ≤ U²` coprime to `P_g`, let `H₁, H₂ ∈ C_c^∞(ℝ)` be supported in `[1/2, 2N]` and
`F ∈ C_c^∞(ℝ)`. Then the transfer block `ℬ_{H₀,R}(D; w, H₁, H₂, F)` equals the transfer Mellin
expression `ℐ₁(D, U, N, H₀, R; w, H₁, H₂, F)` (the contour at `σ = 1`). -/
theorem transferNonzeroBlock_eq_transferMellinExpression (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (D U N H₀ R : ℝ) (w : ℕ →₀ ℂ) (H₁ H₂ F : ℝ → ℂ)
    (hD : Real.exp 16 ≤ D) (hU : 1 ≤ U) (hN : 1 ≤ N) (hH₀ : ∃ j : ℕ, H₀ = 2 ^ j)
        (hR : ∃ j : ℕ, R = 2 ^ j)
    (hw : ∀ v ∈ w.support, 0 < v ∧ (v : ℝ) ≤ U ^ 2 ∧ Nat.Coprime v (badProduct g))
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (hH₁s : Function.support H₁ ⊆ Set.Icc (1 / 2) (2 * N))
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) (hH₂s : Function.support H₂ ⊆ Set.Icc (1 / 2) (2 * N))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    transferNonzeroBlock g D U N H₀ R w H₁ H₂ F =
      transferMellinExpression g D U N H₀ R 1 w H₁ H₂ F := by
  classical
  have hD1 : 1 < D :=
    lt_of_lt_of_le (by have := Real.add_one_lt_exp (by norm_num : (16:ℝ) ≠ 0); linarith) hD
  have hH0pos : 0 < H₀ := by obtain ⟨j, rfl⟩ := hH₀; positivity
  have hRpos : 0 < R := by obtain ⟨j, rfl⟩ := hR; positivity
  unfold transferMellinExpression
  rw [ite_eq_left ⟨hD1, by linarith, by linarith, hH0pos, hRpos⟩]
  unfold transferNonzeroBlock
  rw [Finset.mul_sum]
  -- restrict the block's `v`-sum to `v` coprime to `P_g`
  have h2P : 2 ∣ badProduct g := by
    unfold badProduct
    apply Finset.dvd_prod_of_mem
    have hlev : 1 ≤ level g := g.one_le_q
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, by omega⟩
  have hsub : (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun v => Nat.Coprime v (badProduct g)) ⊆
      (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd := by
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rw [Nat.odd_iff]
    by_contra h
    have h2v : 2 ∣ v := by omega
    have := Nat.Coprime.coprime_dvd_left h2v hv.2
    exact absurd (Nat.Coprime.coprime_dvd_right h2P this) (by norm_num)
  rw [← Finset.sum_subset hsub (fun v hv hv' => by
    have hw0 : w v = 0 := by
      by_contra h
      exact hv' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
        (hw v (Finsupp.mem_support_iff.mpr h)).2.2⟩)
    rw [hw0, zero_mul, mul_zero])]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  obtain ⟨hvI, hvP⟩ := Finset.mem_filter.mp hv
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
  change ((D / 2 : ℝ) : ℂ) *
      (w v * ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
      (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        transferBlockSummand g D H₀ R H₁ H₂ F v n1 n2) = _
  rw [sum_transferBlockSummand_reindex g D N H₀ R H₁ H₂ F hH0pos v hv1 hvP, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  obtain ⟨hbI, -, hbP, -⟩ := Finset.mem_filter.mp hb
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  obtain ⟨hdd, hvd⟩ := Finset.mem_filter.mp hd
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e1 he1 => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun r hr => transferBlockSummand_param_eq g D N H₀ R w H₁ H₂ F hD
    hH₀ hR hF hFc v b d e1 hv1 hvP hb1 hbP hdd hvd he1 r hr)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun eps heps => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have heps' : eps = 1 ∨ eps = -1 := by simpa using heps
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  rw [transferMellinTerm_eq_tsum hRP g D N H₀ R w H₁ H₂ F hD hH₀ hR hH₁ hH₁s hH₂ hH₂s hF hFc
    v b d e1 hb1 hdd he1 eps heps' t ht1]
  rw [tsum_eq_sum (s := transferPairSet g N v b d e1) (fun r hr =>
    transferPairTerm_eq_zero_of_notMem g D N H₀ R w H₁ H₂ F hH₁s hH₂s v b d e1 hv1 hvP hb1 hbP hdd
      hvd he1 eps t r hr)]

end AnalyticRankExpDecay

end
