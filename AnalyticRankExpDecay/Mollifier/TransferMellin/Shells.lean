module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Analysis.Mellin.CompactSupport
import AnalyticRankExpDecay.Mollifier.LegsContinuation
import AnalyticRankExpDecay.Mollifier.PoissonSeminorm
import AnalyticRankExpDecay.Mollifier.ShellMellinDecay
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Majorization
import Mathlib.Tactic.Lemma

/-!
# The transfer Mellin identity: the expanded terms

The transfer block `ℬ_{H₀,R}(D; w, H₁, H₂, F)` (`transferNonzeroBlock`) is a sum over
`(v, n₁, n₂)`, and the transfer Mellin expression `ℐ₁(D, U, N, H₀, R; w, H₁, H₂, F)`
(`transferMellinExpression` on the line `σ = 1`) is a sum of transfer Mellin terms indexed by
`(v, b, d, e₁, ε, t)`. This file sets up the bookkeeping shared by the two sides of the identity
`ℬ = ℐ₁` proved in `AnalyticRankExpDecay.Mollifier.TransferMellin.Identity`, and expands each transfer Mellin
term as a finite sum over pairs `(r₁, r₂)`: the triple vertical integral is evaluated by Mellin
inversion of the compactly supported weights `H₁`, `H̄₂` and of the shell profile
`x ↦ G(x) F̃_R(εα/x)`.

## Main definitions

* `transferBlockSummand`: the summand of `transferNonzeroBlock` at `(v, n₁, n₂)`.
* `transferIndexJ`: the index `J = a₀(v, b) d b² / v`.
* `transferRangeT`: the range `⌊8 R c H₀ / (b² D)⌋` of the variable `t`.
* `transferPairSet`, `transferPairTerm`: the finite set of pairs `(r₁, r₂)` and the `r`-terms.

## Main results

* `transferMellinTerm_eq_tsum`: a transfer Mellin term is the sum of its `r`-terms.
* `transferPairTerm_eq_zero_of_notMem`: the `r`-terms vanish off `transferPairSet`.
* `shellProfile_eq_zero_of_large`: the shell profile vanishes beyond the frequency cutoff.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The summands and the index sets -/

/-- The summand of `transferNonzeroBlock` at `(v, n₁, n₂)` (without `D/2` and `w_v`). -/
noncomputable def transferBlockSummand (g : HolomorphicNewform) (D H0 R : ℝ) (H1 H2 F : ℝ → ℂ)
    (v n1 n2 : ℕ) : ℂ :=
  (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
      H1 (n1 : ℝ) * (starRingEnd ℂ) (H2 (n2 : ℝ)) /
      (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
    ((liCutoff (((v * n1 * n2 : ℕ) : ℝ) / H0) : ℝ) : ℂ) *
    ∑' k : ℤ, if k = 0 then 0 else
      ((-1 : ℂ) ^ k * quadraticGauss k (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
        arithmeticFourierShell F R ((k : ℝ) * D / (2 * ((v * n1 * n2 : ℕ) : ℝ)))

/-- `J = a₀ d b² / v`. -/
def transferIndexJ (v b d : ℕ) : ℕ := outsideSquarepartRadical v b * d * b ^ 2 / v

/-- The `t`-range bound `⌊8 R c H₀ / (b² D)⌋`. -/
noncomputable def transferRangeT (D H0 R : ℝ) (b d : ℕ) : ℕ :=
  ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊

/-- The finite set of `(r₁, r₂)` in the product parametrization (for given `v, b, d, e₁`). -/
noncomputable def transferPairSet (g : HolomorphicNewform) (N : ℝ) (v b d e1 : ℕ) :
    Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊2 * N⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * N⌋₊)).filter (fun r =>
    e1 * r.1 ≤ ⌊2 * N⌋₊ ∧ transferIndexJ v b d / e1 * r.2 ≤ ⌊2 * N⌋₊ ∧ Squarefree (r.1 * r.2) ∧
      Nat.Coprime (r.1 * r.2) (2 * v * b) ∧ Nat.Coprime r.1 r.2 ∧
      Nat.Coprime (e1 * r.1 * (transferIndexJ v b d / e1 * r.2)) (badProduct g))

/-- The `r`-th term of the expanded transfer Mellin term. -/
noncomputable def transferPairTerm (g : HolomorphicNewform) (D H0 R : ℝ) (w : ℕ →₀ ℂ)
    (H1 H2 F : ℝ → ℂ) (v b d e1 : ℕ) (eps : ℤ) (t : ℕ) (r : ℕ × ℕ) : ℂ :=
  let a0 : ℕ := outsideSquarepartRadical v b
  let A : ℕ := a0 * d
  let J : ℕ := A * b ^ 2 / v
  let e2 : ℕ := J / e1
  let c : ℕ := natRadical b / d
  let alpha : ℝ := (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0)
  let m : ℤ := eps * (c : ℤ) * (t : ℤ)
  let rr : ℕ := squareRootOfSquarePart m
  let k1 : ℤ := m / ((rr : ℤ) ^ 2)
  let Saux : Finset ℕ := badPrimes g ∪ (v * b * rr).primeFactors
  (((D : ℂ) * w v * (normalizedHeckeCoeff g e1 : ℝ) * (normalizedHeckeCoeff g e2 : ℝ)) /
      (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ))) *
    ((-1 : ℂ) ^ t * quadraticCharacter m (A : ℤ) * (squarefreeRamanujanFactor c t : ℂ)) *
    ((if 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ Squarefree (r.1 * r.2) ∧
          Nat.Coprime (r.1 * r.2) (∏ p ∈ Saux.filter Nat.Prime, p) then
        ((normalizedHeckeCoeff g r.1 : ℝ) : ℂ) * quadraticCharacter (frequencyDiscriminant k1)
            (r.1 : ℤ) *
          ((normalizedHeckeCoeff g r.2 : ℝ) : ℂ) * quadraticCharacter (frequencyDiscriminant k1)
              (r.2 : ℤ)
      else 0) * ((r.1 * r.2 : ℕ) : ℂ)⁻¹ * H1 ((e1 * r.1 : ℕ) : ℝ) *
      (starRingEnd ℂ) (H2 ((e2 * r.2 : ℕ) : ℝ)) *
      ((liCutoff (((r.1 * r.2 : ℕ) : ℝ) / (H0 / ((A : ℝ) * (b : ℝ) ^ 2))) : ℝ) : ℂ) *
        arithmeticFourierShell F R ((eps : ℝ) * alpha /
          (((r.1 * r.2 : ℕ) : ℝ) / (H0 / ((A : ℝ) * (b : ℝ) ^ 2)))))

lemma coprime_of_coprime_prod_primes {S : Finset ℕ} {n M : ℕ}
    (h : Nat.Coprime n (∏ p ∈ S.filter Nat.Prime, p)) (hM : ∀ p, p.Prime → p ∣ M → p ∈ S) :
    Nat.Coprime n M := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpM
  have hpS : p ∈ S.filter Nat.Prime := Finset.mem_filter.mpr ⟨hM p hp hpM, hp⟩
  have hdvd : p ∣ ∏ q ∈ S.filter Nat.Prime, q := Finset.dvd_prod_of_mem _ hpS
  have h1 : p ∣ Nat.gcd n (∏ q ∈ S.filter Nat.Prime, q) := Nat.dvd_gcd hpn hdvd
  rw [h] at h1
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1)

private lemma coprime_radical_of_coprime {b P : ℕ} (hb : Nat.Coprime b P) :
    Nat.Coprime (natRadical b) P := by
  unfold natRadical
  exact Nat.Coprime.prod_left (fun p hp => Nat.Coprime.coprime_dvd_left
    (Nat.dvd_of_mem_primeFactors hp) hb)

private lemma coprime_outsideSquarepartRadical_of_coprime {v b P : ℕ} (hv : Nat.Coprime v P) :
    Nat.Coprime (outsideSquarepartRadical v b) P := by
  unfold outsideSquarepartRadical
  exact Nat.Coprime.prod_left (fun p hp => Nat.Coprime.coprime_dvd_left
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hv)

lemma coprime_transferIndexJ {v b d P : ℕ} (hv : Nat.Coprime v P) (hb : Nat.Coprime b P)
    (hd : d ∣ natRadical b) (hvd : v ∣ outsideSquarepartRadical v b * d * b ^ 2) :
    Nat.Coprime (transferIndexJ v b d) P := by
  unfold transferIndexJ
  have h : Nat.Coprime (outsideSquarepartRadical v b * d * b ^ 2) P :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨coprime_outsideSquarepartRadical_of_coprime hv,
        Nat.Coprime.coprime_dvd_left hd (coprime_radical_of_coprime hb)⟩,
      Nat.Coprime.pow_left 2 hb⟩
  exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hvd) h

lemma coprime_badProduct_of_coprime_prod_primes (g : HolomorphicNewform) {S : Finset ℕ} {n : ℕ}
    (hS : badPrimes g ⊆ S) (h : Nat.Coprime n (∏ p ∈ S.filter Nat.Prime, p)) :
    Nat.Coprime n (badProduct g) := by
  apply coprime_of_coprime_prod_primes h
  intro p hp hpP
  unfold badProduct at hpP
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpP
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  exact hS hq

lemma one_le_and_le_floor_of_support {H : ℝ → ℂ} {N : ℝ}
    (hs : Function.support H ⊆ Set.Icc (1 / 2) (2 * N)) {n : ℕ} (hn : H (n : ℝ) ≠ 0) :
    1 ≤ n ∧ n ≤ ⌊2 * N⌋₊ := by
  obtain ⟨h1, h2⟩ := hs hn
  constructor
  · by_contra h
    have : n = 0 := by omega
    subst this; norm_num at h1
  · exact Nat.le_floor h2

/-! ### Expansion of a transfer Mellin term -/

/-- The shell profile `x ↦ G(x) F̃_R(εα/x)` is smooth on `(0,∞)` and supported in `[3/4, 2]`. -/
private lemma contDiffOn_and_support_shellProfile {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) {R α : ℝ} (hR : 0 < R) (hα : 0 < α) {eps : ℤ}
    (heps : eps = 1 ∨ eps = -1) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * α / x)) (Set.Ioi 0) ∧
      Function.support
        (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * α / x)) ⊆
        Set.Icc (3 / 4) 2 := by
  have hQ := Mollifier.quadraticPoissonTransform_contDiff hF hFc
  have habs : ∀ x : ℝ, 0 < x → |(eps : ℝ) * α / x| = α / x := by
    intro x hx
    rcases heps with rfl | rfl <;>
      simp [abs_div, abs_of_pos hα, abs_of_pos hx]
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => α / x) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun x hx => ne_of_gt hx)
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (eps : ℝ) * α / x) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun x hx => ne_of_gt hx)
  have hli : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (liCutoff x : ℂ)) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp (liCutoff_contDiff (n := ⊤))).contDiffOn
  have hQy : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => quadraticPoissonTransform F ((eps : ℝ) * α / x))
      (Set.Ioi 0) := hQ.comp_contDiffOn hy
  refine ⟨?_, ?_⟩
  · by_cases hR1 : R = 1
    · have hEq : Set.EqOn
          (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * α / x))
          (fun x => (liCutoff x : ℂ) * (((Real.smoothTransition (2 - α / x) : ℝ) : ℂ) *
            quadraticPoissonTransform F ((eps : ℝ) * α / x))) (Set.Ioi 0) := by
        intro x hx
        simp only [arithmeticFourierShell, ite_eq_left hR1, arithmeticShellCutoff, habs x hx]
      refine ContDiffOn.congr ?_ hEq
      refine hli.mul (ContDiffOn.mul ?_ hQy)
      exact (Complex.ofRealCLM.contDiff.comp hst).comp_contDiffOn (contDiffOn_const.sub hinv)
    · have hEq : Set.EqOn
          (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * α / x))
          (fun x => (liCutoff x : ℂ) * (((Real.smoothTransition (2 - α / x / R) -
            Real.smoothTransition (2 - 2 * (α / x) / R) : ℝ) : ℂ) *
            quadraticPoissonTransform F ((eps : ℝ) * α / x))) (Set.Ioi 0) := by
        intro x hx
        have h1 : |(eps : ℝ) * α / x / R| = α / x / R := by
          rw [abs_div, habs x hx, abs_of_pos hR]
        have h2 : |2 * ((eps : ℝ) * α / x) / R| = 2 * (α / x) / R := by
          rw [abs_div, abs_mul, habs x hx, abs_of_pos hR, abs_two]
        simp only [arithmeticFourierShell, ite_eq_right hR1, arithmeticShellCutoff, h1, h2]
      refine ContDiffOn.congr ?_ hEq
      refine hli.mul (ContDiffOn.mul ?_ hQy)
      refine (Complex.ofRealCLM.contDiff).comp_contDiffOn ?_
      refine (hst.comp_contDiffOn (contDiffOn_const.sub (hinv.div_const R))).sub
        (hst.comp_contDiffOn (contDiffOn_const.sub ((contDiffOn_const.mul hinv).div_const R)))
  · intro x hx
    by_contra hmem
    apply hx
    simp only [liCutoff_eq_zero_of_notMem hmem, Complex.ofReal_zero, zero_mul]

/-- The transfer Mellin term is the sum of the `r`-terms. -/
lemma transferMellinTerm_eq_tsum (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (D N H0 R : ℝ) (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hD : Real.exp 16 ≤ D) (hH₀ : ∃ j : ℕ, H0 = 2 ^ j) (hR : ∃ j : ℕ, R = 2 ^ j)
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H1) (hH₁s : Function.support H1 ⊆ Set.Icc (1 / 2) (2 * N))
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H2) (hH₂s : Function.support H2 ⊆ Set.Icc (1 / 2) (2 * N))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (v b d e1 : ℕ) (hb : 1 ≤ b) (hd : d ∈ (natRadical b).divisors)
    (he1 : e1 ∈ (transferIndexJ v b d).divisors)
    (eps : ℤ) (heps : eps = 1 ∨ eps = -1) (t : ℕ) (ht : 1 ≤ t) :
    transferMellinTerm g D H0 R 1 w H1 H2 F v b d e1 eps t =
      ∑' r : ℕ × ℕ, transferPairTerm g D H0 R w H1 H2 F v b d e1 eps t r := by
  classical
  unfold transferMellinTerm
  simp only []
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hD1 : 1 < D := lt_of_lt_of_le (by
    have := Real.add_one_lt_exp (by norm_num : (16:ℝ) ≠ 0); linarith) hD
  have hL : 0 < Real.log D := Real.log_pos hD1
  have hH0 : 0 < H0 := by obtain ⟨j, rfl⟩ := hH₀; positivity
  have hRpos : 0 < R := by obtain ⟨j, rfl⟩ := hR; positivity
  have hrad0 : natRadical b ≠ 0 := by
    unfold natRadical
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  obtain ⟨hdrad, -⟩ := Nat.mem_divisors.mp hd
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdrad (Nat.pos_of_ne_zero hrad0)
  have hc1 : 1 ≤ natRadical b / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hrad0) hdrad) hd1
  have ha01 : 1 ≤ outsideSquarepartRadical v b := by
    unfold outsideSquarepartRadical
    exact Finset.one_le_prod (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
  obtain ⟨he1J, hJ0⟩ := Nat.mem_divisors.mp he1
  have he11 : 1 ≤ e1 := Nat.pos_of_dvd_of_pos he1J (Nat.pos_of_ne_zero hJ0)
  have he21 : 1 ≤ transferIndexJ v b d / e1 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) he1J) he11
  set c : ℕ := natRadical b / d with hcdef
  set α : ℝ := (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0) with hαdef
  have hα : 0 < α := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  set A : ℕ := outsideSquarepartRadical v b * d with hAdef
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set X : ℝ := H0 / ((A : ℝ) * (b : ℝ) ^ 2) with hXdef
  have hX : 0 < X := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  -- the three Mellin pairs
  set τ : ℝ := 1 / Real.log D with hτdef
  have hτ : 0 < τ := by positivity
  have P1 := MellinCompact.mellinPair_of_compact hH₁.contDiffOn (by norm_num : (0 : ℝ) < 1 / 2)
    hH₁s τ
  have hH₂c : ContDiff ℝ (⊤ : ℕ∞) (fun x => (starRingEnd ℂ) (H2 x)) :=
    Complex.conjCLE.contDiff.comp hH₂
  have hH₂cs : Function.support (fun x => (starRingEnd ℂ) (H2 x)) ⊆ Set.Icc (1 / 2) (2 * N) := by
    intro x hx; apply hH₂s; intro h; apply hx; simp [h]
  have P2 := MellinCompact.mellinPair_of_compact hH₂c.contDiffOn (by norm_num : (0 : ℝ) < 1 / 2)
    hH₂cs τ
  obtain ⟨hsm, hss⟩ := contDiffOn_and_support_shellProfile hF hFc hRpos hα heps
  have P3 : MellinCompact.MellinPair (shellMellinKernel F R α eps)
      (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * α / x)) 1 :=
    MellinCompact.mellinPair_of_compact hsm (by norm_num : (0 : ℝ) < 3 / 4) hss 1
  -- the frequency data
  set m : ℤ := eps * (c : ℤ) * (t : ℤ) with hmdef
  have hm0 : m ≠ 0 := by
    have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have he0 : eps ≠ 0 := by rcases heps with rfl | rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero he0 hc0) ht0
  obtain ⟨hmk, hk1sq⟩ := (⟨(div_sq_squareRootOfSquarePart_mul m).symm,
    squarefree_div_sq_squareRootOfSquarePart hm0⟩ : _ ∧ _)
  set rr : ℕ := squareRootOfSquarePart m with hrrdef
  set k1 : ℤ := m / ((rr : ℤ) ^ 2) with hk1def
  have hk10 : k1 ≠ 0 := by
    intro h; apply hm0; rw [hmk, h, zero_mul]
  have hΔ := isFundamental_frequencyDiscriminant hk1sq
  set Saux : Finset ℕ := badPrimes g ∪ (v * b * rr).primeFactors with hSauxdef
  have hS : badPrimes g ⊆ Saux := Finset.subset_union_left
  set a : ℕ × ℕ → ℂ := fun r => if 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ Squarefree (r.1 * r.2) ∧
          Nat.Coprime (r.1 * r.2) (∏ p ∈ Saux.filter Nat.Prime, p) then
        ((normalizedHeckeCoeff g r.1 : ℝ) : ℂ) *
          quadraticCharacter (frequencyDiscriminant k1) (r.1 : ℤ) *
          ((normalizedHeckeCoeff g r.2 : ℝ) : ℂ) *
          quadraticCharacter (frequencyDiscriminant k1) (r.2 : ℤ)
      else 0 with hadef
  have ha : ∀ r, a r ≠ 0 → 1 ≤ r.1 ∧ 1 ≤ r.2 := by
    intro r hr
    simp only [a] at hr
    split_ifs at hr with h
    · exact ⟨h.1, h.2.1⟩
    · exact absurd rfl hr
  -- summability
  obtain ⟨hsumL, -⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP g 2 (by norm_num)
  set u : ℕ → ℝ := fun n => ‖((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 : ℂ))‖
  have hu0 : ∀ n, 0 ≤ u n := fun n => norm_nonneg _
  have hu : ∀ n, 1 ≤ n → u n = |normalizedHeckeCoeff g n| * (n : ℝ) ^ (-(1 + 1 : ℝ)) := by
    intro n hn
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    norm_num
  have hsum : Summable (fun r : ℕ × ℕ =>
      ‖a r‖ * ((r.1 : ℝ) ^ (-(1 + 1 : ℝ)) * (r.2 : ℝ) ^ (-(1 + 1 : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
      (Summable.mul_of_nonneg hsumL hsumL hu0 hu0)
    by_cases hr : a r = 0
    · rw [hr, norm_zero, zero_mul]; exact mul_nonneg (hu0 _) (hu0 _)
    obtain ⟨h1, h2⟩ := ha r hr
    rw [hu r.1 h1, hu r.2 h2]
    have hcond : ‖a r‖ ≤ |normalizedHeckeCoeff g r.1| * |normalizedHeckeCoeff g r.2| := by
      simp only [a]
      split_ifs
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hχ1 := norm_quadraticCharacter_le_one (frequencyDiscriminant k1) r.1
        have hχ2 := norm_quadraticCharacter_le_one (frequencyDiscriminant k1) r.2
        calc _ ≤ |normalizedHeckeCoeff g r.1| * 1 * |normalizedHeckeCoeff g r.2| * 1 := by
              gcongr
          _ = _ := by ring
      · rw [norm_zero]; positivity
    calc _ ≤ (|normalizedHeckeCoeff g r.1| * |normalizedHeckeCoeff g r.2|) *
          ((r.1 : ℝ) ^ (-(1 + 1 : ℝ)) * (r.2 : ℝ) ^ (-(1 + 1 : ℝ))) := by gcongr
      _ = _ := by ring
  -- the leg series on the lines
  have hLeg : ∀ s w1 w2 : ℂ, s.re = 1 → w1.re = τ → w2.re = τ →
      squarefreeLegContinuation g (frequencyDiscriminant k1) Saux (1 + s + w1) (1 + s + w2) =
        ∑' r : ℕ × ℕ, a r * (r.1 : ℂ) ^ (-(1 + s + w1)) * (r.2 : ℂ) ^ (-(1 + s + w2)) := by
    intro s w1 w2 hs hw1 hw2
    have hz1 : 1 < (1 + s + w1).re := by simp [hs, hw1]; linarith
    have hz2 : 1 < (1 + s + w2).re := by simp [hs, hw2]; linarith
    rw [← squarefreeLegSeries_eq_continuation hRP g _ Saux _ _ hz1 hz2]
    unfold squarefreeLegSeries
    rw [ite_eq_left ⟨hz1, hz2⟩]
    congr 1
    funext r
    simp only [a]
    split_ifs <;> ring
  rw [MellinCompact.triple_vertical_eval (σ := 1) (τ := τ) hτ.le P1 P2 P3 e1
    (A * b ^ 2 / v / e1) he11 he21 X hX a ha hsum _ hLeg]
  rw [← tsum_mul_left]
  congr 1
  funext r
  unfold transferPairTerm
  simp only [a, hcdef, hAdef, hXdef, hmdef, hrrdef, hk1def, hSauxdef, hαdef]
  ring

/-- The `r`-terms vanish off `transferPairSet`. -/
lemma transferPairTerm_eq_zero_of_notMem (g : HolomorphicNewform) (D N H0 R : ℝ) (w : ℕ →₀ ℂ)
    (H1 H2 F : ℝ → ℂ)
    (hH₁s : Function.support H1 ⊆ Set.Icc (1 / 2) (2 * N))
    (hH₂s : Function.support H2 ⊆ Set.Icc (1 / 2) (2 * N))
    (v b d e1 : ℕ) (hv : 1 ≤ v) (hvP : Nat.Coprime v (badProduct g)) (hb : 1 ≤ b)
    (hbP : Nat.Coprime b (badProduct g))
    (hd : d ∈ (natRadical b).divisors) (hvd : v ∣ outsideSquarepartRadical v b * d * b ^ 2)
    (he1 : e1 ∈ (transferIndexJ v b d).divisors)
    (eps : ℤ) (t : ℕ) (r : ℕ × ℕ) (hr : r ∉ transferPairSet g N v b d e1) :
    transferPairTerm g D H0 R w H1 H2 F v b d e1 eps t r = 0 := by
  by_contra hne
  apply hr
  unfold transferPairTerm at hne
  simp only at hne
  set rr := squareRootOfSquarePart (eps * ((natRadical b / d : ℕ) : ℤ) * (t : ℤ))
  set Saux := badPrimes g ∪ (v * b * rr).primeFactors
  have hcond : 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ Squarefree (r.1 * r.2) ∧
      Nat.Coprime (r.1 * r.2) (∏ p ∈ Saux.filter Nat.Prime, p) := by
    by_contra hc
    apply hne
    rw [ite_eq_right hc]
    simp
  have hH1 : H1 ((e1 * r.1 : ℕ) : ℝ) ≠ 0 := fun h => hne (by rw [h]; simp)
  have hH2 : H2 ((outsideSquarepartRadical v b * d * b ^ 2 / v / e1 * r.2 : ℕ) : ℝ) ≠ 0 :=
    fun h => hne (by rw [h]; simp)
  obtain ⟨hn1a, hn1b⟩ := one_le_and_le_floor_of_support hH₁s hH1
  obtain ⟨hn2a, hn2b⟩ := one_le_and_le_floor_of_support hH₂s hH2
  obtain ⟨hr1, hr2, hsq, hcop⟩ := hcond
  have hdvd : d ∣ natRadical b := Nat.dvd_of_mem_divisors hd
  have hrr : 0 < rr := squareRootOfSquarePart_pos _
  have hcop2vb : Nat.Coprime (r.1 * r.2) (2 * v * b) := by
    apply coprime_of_coprime_prod_primes hcop
    intro p hp hpd
    have hb0 : b ≠ 0 := by omega
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h']
        exact Finset.mem_union_left _ (g.two_mem_badPrimes)
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _, by positivity⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _, by positivity⟩)
  have hJP := coprime_transferIndexJ (b := b) (d := d) hvP hbP hdvd hvd
  have he1J : e1 ∣ transferIndexJ v b d := Nat.dvd_of_mem_divisors he1
  have hrP : Nat.Coprime (r.1 * r.2) (badProduct g) :=
    coprime_badProduct_of_coprime_prod_primes g Finset.subset_union_left hcop
  have he1P : Nat.Coprime e1 (badProduct g) := Nat.Coprime.coprime_dvd_left he1J hJP
  have he2P : Nat.Coprime (transferIndexJ v b d / e1) (badProduct g) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd he1J) hJP
  have he1pos : 1 ≤ e1 := by
    rcases Nat.eq_zero_or_pos e1 with h | h
    · rw [h, zero_mul] at hn1a; omega
    · exact h
  have he2pos : 1 ≤ transferIndexJ v b d / e1 := by
    rcases Nat.eq_zero_or_pos (transferIndexJ v b d / e1) with h | h
    · change 1 ≤ transferIndexJ v b d / e1 * r.2 at hn2a
      rw [h, zero_mul] at hn2a; omega
    · exact h
  unfold transferPairSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨hr1, le_trans (Nat.le_mul_of_pos_left _ he1pos) hn1b⟩,
    ⟨hr2, le_trans (Nat.le_mul_of_pos_left _ he2pos) hn2b⟩⟩, hn1b, hn2b, hsq, hcop2vb,
    Nat.coprime_of_squarefree_mul hsq, ?_⟩
  rw [show e1 * r.1 * (transferIndexJ v b d / e1 * r.2) = e1 * (transferIndexJ v b d / e1) *
      (r.1 * r.2) by ring]
  exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨he1P, he2P⟩, hrP⟩

/-- The shell profile vanishes identically on `(0,∞)` beyond the frequency cutoff. -/
lemma shellProfile_eq_zero_of_large {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) {D H0 R : ℝ} (hD : 0 < D) (hH0 : 0 < H0)
    (hR : ∃ j : ℕ, R = 2 ^ j) {c b t : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b) (ht : 1 ≤ t) (eps : ℤ)
    (heps : eps = 1 ∨ eps = -1)
    (hlarge : 8 * R * (c : ℝ) * H0 / ((b : ℝ) ^ 2 * D) < t) {x : ℝ} (hx : 0 < x) :
    (liCutoff x : ℂ) * arithmeticFourierShell F R
      ((eps : ℝ) * ((t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0)) / x) = 0 := by
  have hRpos : 0 < R := by obtain ⟨j, rfl⟩ := hR; positivity
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hα : 0 < (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0) := by positivity
  obtain ⟨hcd, hsupp⟩ := contDiffOn_and_support_shellProfile hF hFc hRpos hα heps
  have hpair := MellinCompact.mellinPair_of_compact hcd (by norm_num : (0 : ℝ) < 3 / 4) hsupp 1
  rw [← hpair.inv x hx]
  have hzero : ∀ s : ℂ, mellinTransform (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R
      ((eps : ℝ) * ((t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0)) / x)) s = 0 := by
    intro s
    have hε' : eps = -1 ∨ eps = 1 := heps.symm
    exact shellMellinKernel_eq_zero_of_large F D H0 c b t R hD hH0 hcpos hbpos hR eps hε'
      hlarge s
  unfold verticalIntegral
  simp [hzero]

lemma tsum_int_eq_sum_sign_mul (f : ℤ → ℂ) (d₀ T : ℕ) (hd₀ : 1 ≤ d₀)
    (hf : ∀ k, f k ≠ 0 → ∃ eps ∈ ({1, -1} : Finset ℤ), ∃ t ∈ Finset.Icc 1 T,
      k = (d₀ : ℤ) * eps * t) :
    ∑' k, f k = ∑ eps ∈ ({1, -1} : Finset ℤ), ∑ t ∈ Finset.Icc 1 T, f ((d₀ : ℤ) * eps * t) := by
  classical
  set S := (({1, -1} : Finset ℤ) ×ˢ Finset.Icc 1 T).image
    (fun q : ℤ × ℕ => (d₀ : ℤ) * q.1 * q.2) with hS
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image, Finset.sum_product]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc] at hx hy
    have hd : (d₀ : ℤ) ≠ 0 := by exact_mod_cast (show d₀ ≠ 0 by omega)
    have h1 : x.1 * (x.2 : ℤ) = y.1 * (y.2 : ℤ) := by
      have := hxy; simp only at this
      have h' : (d₀ : ℤ) * (x.1 * x.2) = d₀ * (y.1 * y.2) := by linarith [this]
      exact mul_left_cancel₀ hd h'
    obtain ⟨⟨hx1 | hx1, hx2⟩, ⟨hy1 | hy1, hy2⟩⟩ := And.intro hx hy <;>
      · rw [hx1, hy1] at h1
        apply Prod.ext
        · omega
        · omega
  · intro k hk
    by_contra hne
    obtain ⟨eps, heps, t, ht, rfl⟩ := hf k hne
    exact hk (Finset.mem_image.mpr ⟨(eps, t), Finset.mem_product.mpr ⟨heps, ht⟩, rfl⟩)

lemma block_scalar_identity {D A J n b c d₀ : ℝ} (hA : 0 < A) (hJ : 0 < J) (hn : 0 < n)
    (hb : 0 < b) (hc : 0 < c) (hcd : c * d₀ = b ^ 2) :
    (D / 2) * (d₀ * Real.sqrt (A * n)) / (Real.sqrt (J * n) * (A * n * b ^ 2)) =
      D / (2 * c * Real.sqrt (A * J)) * n⁻¹ := by
  rw [Real.sqrt_mul hA.le, Real.sqrt_mul hJ.le, Real.sqrt_mul hA.le]
  have hsA := Real.sqrt_pos.mpr hA
  have hsJ := Real.sqrt_pos.mpr hJ
  have hsn := Real.sqrt_pos.mpr hn
  have hA2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hd₀ : d₀ = b ^ 2 / c := by field_simp; linarith
  rw [hd₀]
  field_simp
  rw [hA2]

lemma shell_argument_eq {D H0 ℓ b c d₀ : ℝ} (j : ℝ) (eps : ℝ) (t : ℝ) (hjt : j = eps * t)
    (hH0 : 0 < H0) (hℓ : 0 < ℓ) (hc : 0 < c) (hcd : c * d₀ = b ^ 2) :
    d₀ * j * D / (2 * ℓ) = eps * (t * b ^ 2 * D / (2 * c * H0)) / (ℓ / H0) := by
  rw [← hcd, hjt]
  field_simp




end AnalyticRankExpDecay

end
