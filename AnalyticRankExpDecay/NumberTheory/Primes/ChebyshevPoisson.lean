module

public import AnalyticRankExpDecay.Twists.Defs

import PrimeNumberTheoremAnd.Consequences
import PrimeNumberTheoremAnd.IEANTN.Mertens
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Lemma

/-!
# Mertens, Chebyshev, primes in short intervals, and Poisson summation on a residue class

Four classical results, in the form used for the averages over discriminants. Sums over primes
`p ≤ x` are written as sums over `(Finset.Iic ⌊x⌋₊).filter Nat.Prime`. Mertens' and Chebyshev's
estimates are derived from PrimeNumberTheoremAnd's versions; the count of primes in
`[√A, √(2A)]` follows from the prime number theorem; Poisson summation over `r ≡ b (mod q)` is
Mathlib's Poisson summation formula for the Schwartz function `t ↦ F((qt + b)/X)`.

## Main results

* `mertens_prime_harmonic`: `|∑_{p ≤ x} 1/p - log log x| ≤ C` for `x ≥ 2`.
* `chebyshev_prime_log_sum_le`: `∑_{p ≤ x} log p ≤ C x` for `x ≥ 2`.
* `prime_count_sqrt_interval_lower`: `#{p : √A ≤ p ≤ √(2A)} ≥ c √A / log A` for large `A`.
* `poisson_sum_residue_class`:
  `∑_{r ≡ b (q)} F(r/X) = (X/q) ∑_{k ∈ ℤ} e^{2πikb/q} ℱ₂(F)(kX/q)` for Schwartz `F`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped BigOperators

open scoped Real

open Filter Topology Asymptotics

open MeasureTheory

/-- The primes `≤ N`, filtered from `Iic N` or from `Ioc 0 N`, are the same set. -/
lemma filter_prime_Iic_eq_Ioc (N : ℕ) :
    (Finset.Iic N).filter Nat.Prime = (Finset.Ioc (0 : ℕ) N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩


/-- Summing `f` over the primes `≤ N` is the same whether we use `Iic N` or `Ioc 0 N`. -/
private lemma sum_prime_Iic_eq_Ioc (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ (Finset.Iic N).filter Nat.Prime, f p) =
      (∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, f p) := by
  rw [filter_prime_Iic_eq_Ioc]

/-- The set of primes `≤ N` is the same whether we restrict to `Iic N` or to `Icc 0 N`
(`0 ≤ p` is automatic for naturals). -/
private lemma filter_prime_Iic_eq_Icc (N : ℕ) :
    (Finset.Iic N).filter Nat.Prime = (Finset.Icc 0 N).filter Nat.Prime := by
  ext p
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
  constructor
  · intro h; exact ⟨⟨Nat.zero_le p, h.1⟩, h.2⟩
  · intro h; exact ⟨h.1.2, h.2⟩

/-- Summing `f` over the primes `≤ N` is the same whether we use `Iic N` or `Icc 0 N`. -/
private lemma sum_prime_Iic_eq_Icc (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ (Finset.Iic N).filter Nat.Prime, f p) =
      (∑ p ∈ (Finset.Icc 0 N).filter Nat.Prime, f p) := by
  rw [filter_prime_Iic_eq_Icc]

/-- Mertens' prime harmonic theorem: there is an absolute constant `C > 0` such that for every
`x ≥ 2`, `|∑_{p ≤ x} 1/p - log log x| ≤ C`. -/
theorem mertens_prime_harmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨max C₀ 1, by have : (1 : ℝ) ≤ max C₀ 1 := le_max_right C₀ 1; linarith, ?_⟩
  intro x hx
  rw [sum_prime_Iic_eq_Ioc ⌊x⌋₊]
  calc
    |(∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / ↑p) - Real.log (Real.log x)| ≤ C₀ :=
      hC₀ x hx
    _ ≤ max C₀ 1 := le_max_left C₀ 1

/-- Chebyshev's upper estimate: there is an absolute constant `C` such that
`∑_{p ≤ x} log p ≤ C x` for every `x ≥ 2`. -/
theorem chebyshev_prime_log_sum_le :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ C * x := by
  refine ⟨Real.log 4, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  calc
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p)
        = Chebyshev.theta x := by
      have : (∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p) = Chebyshev.theta x :=
        (Chebyshev.theta_eq_sum_Icc x).symm
      rw [sum_prime_Iic_eq_Icc ⌊x⌋₊]
      exact this
    _ ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx0

/-- The real prime-counting function `π(x) = #{p ≤ ⌊x⌋₊ : p prime}`, as a real-valued function. -/
private noncomputable def piReal (x : ℝ) : ℝ := (⌊x⌋₊.primeCounting : ℝ)

/-- The prime number theorem gives, for every `0 < ε < 1`, eventually
`(1-ε)·x/log x < π(x) < (1+ε)·x/log x`. -/
private lemma primeCounting_twoSided (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (x / Real.log x) < piReal x ∧ piReal x < (1 + ε) * (x / Real.log x) := by
  have hvne : ∀ᶠ x : ℝ in atTop, (x / Real.log x) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    exact div_ne_zero (ne_of_gt (by linarith : (0 : ℝ) < x)) hlog
  have hdiv : Tendsto (fun x : ℝ => piReal x / (x / Real.log x)) atTop (nhds 1) := by
    change Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) / (x / Real.log x)) atTop (nhds 1)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hvne).mp pi_alt'
  have hlo : ∀ᶠ x : ℝ in atTop, (1 - ε) * (x / Real.log x) < piReal x := by
    have hb := (Metric.tendsto_nhds.mp hdiv) ε hε
    filter_upwards [hb, eventually_gt_atTop 1] with x habs hx
    have hxlog : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have h : |piReal x / (x / Real.log x) - 1| < ε := by
      simpa [Real.dist_eq] using habs
    have hgt : 1 - ε < piReal x / (x / Real.log x) := by
      have : -ε < piReal x / (x / Real.log x) - 1 := (abs_lt.mp h).1
      linarith
    exact (lt_div_iff₀ hxlog).mp hgt
  have hhi : ∀ᶠ x : ℝ in atTop, piReal x < (1 + ε) * (x / Real.log x) := by
    have hb := (Metric.tendsto_nhds.mp hdiv) ε hε
    filter_upwards [hb, eventually_gt_atTop 1] with x habs hx
    have hxlog : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have h : |piReal x / (x / Real.log x) - 1| < ε := by
      simpa [Real.dist_eq] using habs
    have hlt : piReal x / (x / Real.log x) < 1 + ε := by
      have : piReal x / (x / Real.log x) - 1 < ε := (abs_lt.mp h).2
      linarith
    exact (div_lt_iff₀ hxlog).mp hlt
  exact hlo.and hhi

/-- The number of primes in `[u, √(2A)]` is at least `π(⌊√(2A)⌋) − π(⌊u⌋)`. -/
private lemma count_primes_interval_ge (u : ℝ) (A : ℝ) :
    let m : ℕ := ⌊Real.sqrt (2 * A)⌋₊
    let N : ℕ := ⌊u⌋₊
    (((Finset.Iic m).filter (fun p : ℕ => Nat.Prime p ∧ u ≤ (p : ℝ))).card : ℝ) ≥
      (((Finset.Iic m).filter Nat.Prime).card : ℝ) -
        (((Finset.Iic N).filter Nat.Prime).card : ℝ) := by
  intro m N
  let P : ℕ → Finset ℕ := fun n => (Finset.Iic n).filter Nat.Prime
  let S : Finset ℕ := (Finset.Iic m).filter (fun p : ℕ => Nat.Prime p ∧ u ≤ (p : ℝ))
  have hsub : S ⊆ P m := by
    intro p hp
    simp only [S, P, Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hdecomp : P m = S ∪ (P m \ S) := by
    ext p
    simp only [P, S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic]
    by_cases hu : u ≤ (p : ℝ) <;> simp [hu]
  have hdisj : Disjoint S (P m \ S) := (Finset.sdiff_disjoint : Disjoint (P m \ S) S).symm
  have hcards : ((P m).card : ℝ) = (S.card : ℝ) + (((P m) \ S).card : ℝ) := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [← hdecomp] at hc
    exact_mod_cast hc
  have hsub2 : P m \ S ⊆ P N := by
    intro p hp
    simp only [P, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic] at hp
    rcases hp with ⟨⟨hpm, hprim⟩, hs⟩
    have hnotu : ¬ (u ≤ (p : ℝ)) := fun h => hs ⟨hpm, hprim, h⟩
    have hpu : (p : ℝ) < u := lt_of_not_ge hnotu
    have hle : p ≤ N := by
      dsimp [N]
      exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ u)).mpr (le_of_lt hpu)
    change p ∈ (Finset.Iic N).filter Nat.Prime
    rw [Finset.mem_filter]
    simp only [Finset.mem_Iic]
    exact ⟨hle, hprim⟩
  have hle2 : (((P m) \ S).card : ℝ) ≤ ((P N).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub2)
  have : (S.card : ℝ) ≥ ((P m).card : ℝ) - ((P N).card : ℝ) := by
    linarith
  simpa [S, P] using this

/-- `√2 > 7/5`. -/
private lemma sqrt2_gt : 7 / 5 < Real.sqrt 2 := by
  have hs : (7 / 5 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h := (sq_lt_sq.mp hs)
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5), abs_of_nonneg (Real.sqrt_nonneg 2)] at h

/-- The count of primes `≤ n` in `(Finset.Iic n).filter Nat.Prime`, as a real, equals
`Nat.primeCounting n`. -/
private lemma primeCounting_eq_card_Iic (n : ℕ) :
    (((Finset.Iic n).filter Nat.Prime).card : ℝ) = (n.primeCounting : ℝ) := by
  have hIcc : (Finset.Iic n).filter Nat.Prime = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨⟨by have := Nat.Prime.two_le h.2; omega, h.1⟩, h.2⟩
    · intro h
      exact ⟨h.1.2, h.2⟩
  rw [hIcc, ← Nat.primesLE_eq_filter_Icc_one]
  exact_mod_cast (Nat.primesLE_card_eq_primeCounting n)

/-- The key asymptotic bound: for `w` larger than a fixed threshold,
`(19/20)√2·w/(log√2 + w) − 21/20 ≥ 1/8`. This is exactly the relative-error estimate of
the prime number theorem converted into an interval lower bound. -/
private lemma prime_interval_w_large (w : ℝ)
    (hw : (47 / 40 : ℝ) * Real.log (Real.sqrt 2) /
        ((19 / 20 : ℝ) * Real.sqrt 2 - (47 / 40 : ℝ)) ≤ w) :
    (1 / 8 : ℝ) ≤
      (19 / 20 : ℝ) * Real.sqrt 2 * w / (Real.log (Real.sqrt 2) + w) -
        (21 / 20 : ℝ) := by
  let κ : ℝ := (19 / 20 : ℝ) * Real.sqrt 2 - (47 / 40 : ℝ)
  have hκ : 0 < κ := by
    dsimp [κ]
    have hbase : (47 / 40 : ℝ) < (19 / 20 : ℝ) * Real.sqrt 2 := by
      have : (47 / 40 : ℝ) < (19 / 20 : ℝ) * (7 / 5 : ℝ) := by norm_num
      exact lt_of_lt_of_le this
        (mul_le_mul_of_nonneg_left (le_of_lt sqrt2_gt) (by norm_num))
    linarith
  have h2gt1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt2_gt]
  have hlogs0 : (0 : ℝ) ≤ Real.log (Real.sqrt 2) := Real.log_nonneg h2gt1.le
  have hlogs : (0 : ℝ) < Real.log (Real.sqrt 2) := Real.log_pos h2gt1
  have hw0 : 0 ≤ w := by
    have hnum : (0 : ℝ) ≤ (47 / 40 : ℝ) * Real.log (Real.sqrt 2) :=
      mul_nonneg (by norm_num) hlogs0
    have hdiv : 0 ≤ (47 / 40 : ℝ) * Real.log (Real.sqrt 2) / κ := div_nonneg hnum hκ.le
    exact le_trans hdiv hw
  have hwlog : 0 < Real.log (Real.sqrt 2) + w := add_pos_of_pos_of_nonneg hlogs hw0
  have hreach : (47 / 40 : ℝ) * Real.log (Real.sqrt 2) ≤ κ * w := by
    calc
      (47 / 40 : ℝ) * Real.log (Real.sqrt 2) =
          κ * ((47 / 40 : ℝ) * Real.log (Real.sqrt 2) / κ) := by
            field_simp [ne_of_gt hκ]
      _ ≤ κ * w := mul_le_mul_of_nonneg_left hw hκ.le
  have htarget : (47 / 40 : ℝ) ≤
      (19 / 20 : ℝ) * Real.sqrt 2 * w / (Real.log (Real.sqrt 2) + w) := by
    apply (le_div_iff₀ hwlog).mpr
    calc
      (47 / 40 : ℝ) * (Real.log (Real.sqrt 2) + w)
          = (47 / 40 : ℝ) * Real.log (Real.sqrt 2) + (47 / 40 : ℝ) * w := by ring
      _ ≤ κ * w + (47 / 40 : ℝ) * w := by nlinarith [hreach]
      _ = (19 / 20 : ℝ) * Real.sqrt 2 * w := by dsimp [κ]; ring
  have hfinal : (47 / 40 : ℝ) - (21 / 20 : ℝ) = (1 / 8 : ℝ) := by norm_num
  have hgo : (47 / 40 : ℝ) - (21 / 20 : ℝ) ≤
      (19 / 20 : ℝ) * Real.sqrt 2 * w / (Real.log (Real.sqrt 2) + w) -
        (21 / 20 : ℝ) := by
    exact sub_le_sub_right htarget (21 / 20 : ℝ)
  rwa [hfinal] at hgo

/-- Primes in a fixed-ratio interval: there is an absolute `c > 0` such that, for all
sufficiently large `A`, the number of primes `p` with `√A ≤ p ≤ √(2A)` is at least
`c √A / log A`. -/
theorem prime_count_sqrt_interval_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
      c * Real.sqrt A / Real.log A ≤
        (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter
          (fun p => Nat.Prime p ∧ Real.sqrt A ≤ p)).card : ℝ) := by
  let ε : ℝ := 1 / 20
  have hεpos : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  have hPNT : ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (x / Real.log x) < piReal x ∧ piReal x < (1 + ε) * (x / Real.log x) :=
    primeCounting_twoSided ε hεpos hε1
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hPNT
  have hlo (x : ℝ) (hx : b ≤ x) : (1 - ε) * (x / Real.log x) < piReal x := (hb x hx).1
  have hhi (x : ℝ) (hx : b ≤ x) : piReal x < (1 + ε) * (x / Real.log x) := (hb x hx).2
  let w₀ : ℝ := (47 / 40 : ℝ) * Real.log (Real.sqrt 2) /
    ((19 / 20 : ℝ) * Real.sqrt 2 - (47 / 40 : ℝ))
  let A₀ : ℝ := max 4 (max (b ^ 2) (Real.exp w₀ ^ 2))
  refine ⟨(1 / 4 : ℝ), by norm_num, A₀, ?_⟩
  intro A hA
  have hApos : 0 ≤ A := by
    have h4 : (4 : ℝ) ≤ A₀ := le_max_left 4 _
    linarith
  have hA₀pad : 2 ≤ Real.sqrt A₀ := by
    have h4 : (4 : ℝ) ≤ A₀ := le_max_left 4 _
    have hsq : Real.sqrt (4 : ℝ) ≤ Real.sqrt A₀ := Real.sqrt_le_sqrt h4
    have h4sq : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    rwa [h4sq] at hsq
  have hsqrtM : Real.sqrt A₀ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
  let u : ℝ := Real.sqrt A
  have hu_ge2 : (2 : ℝ) ≤ u := by
    dsimp [u]
    exact le_trans hA₀pad hsqrtM
  have hu1 : (1 : ℝ) < u := by linarith
  have hu : 0 < u := by linarith [hu_ge2]
  have hbu : b ≤ u := by
    dsimp [u]
    have hb2 : b ^ 2 ≤ A₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hsq : Real.sqrt (b ^ 2) ≤ Real.sqrt A₀ := Real.sqrt_le_sqrt hb2
    have hb' : |b| ≤ Real.sqrt A₀ := by simpa [Real.sqrt_sq_eq_abs] using hsq
    calc
      b ≤ |b| := le_abs_self b
      _ ≤ Real.sqrt A₀ := hb'
      _ ≤ Real.sqrt A := hsqrtM
  have heu : Real.exp w₀ ≤ u := by
    dsimp [u]
    have hE2 : Real.exp w₀ ^ 2 ≤ A₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsq : Real.sqrt (Real.exp w₀ ^ 2) ≤ Real.sqrt A₀ := Real.sqrt_le_sqrt hE2
    have hE : Real.exp w₀ ≤ Real.sqrt A₀ := by
      simpa [Real.sqrt_sq (Real.exp_nonneg w₀)] using hsq
    exact le_trans hE hsqrtM
  have hw : w₀ ≤ Real.log u := (Real.le_log_iff_exp_le hu).mpr heu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hsqA : A = u ^ 2 := by
    dsimp [u]
    exact (Real.sq_sqrt hApos).symm
  have hlogA : Real.log A = 2 * Real.log u := by
    rw [hsqA]
    exact Real.log_pow u 2
  -- interval count ≥ π(√(2A)) − π(u)
  have hpm : (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter Nat.Prime).card : ℝ) =
      piReal (Real.sqrt (2 * A)) := by
    dsimp [piReal]
    exact primeCounting_eq_card_Iic ⌊Real.sqrt (2 * A)⌋₊
  have hpn : (((Finset.Iic ⌊Real.sqrt A⌋₊).filter Nat.Prime).card : ℝ) =
      piReal (Real.sqrt A) := by
    dsimp [piReal]
    exact primeCounting_eq_card_Iic ⌊Real.sqrt A⌋₊
  have hcount :
      (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt A ≤ p)).card : ℝ) ≥
        piReal (Real.sqrt (2 * A)) - piReal (Real.sqrt A) := by
    have hc := count_primes_interval_ge (Real.sqrt A) A
    dsimp at hc
    rw [hpm, hpn] at hc
    exact hc
  -- PNT two-sided bounds at x = √(2A) and x = √A
  have h21d : b ≤ Real.sqrt (2 * A) := by
    have hA2 : A ≤ 2 * A := by nlinarith [hApos]
    have hsq : Real.sqrt A ≤ Real.sqrt (2 * A) := Real.sqrt_le_sqrt hA2
    exact le_trans hbu hsq
  have hPNlo : (1 - ε) * (Real.sqrt (2 * A) / Real.log (Real.sqrt (2 * A))) <
      piReal (Real.sqrt (2 * A)) := hlo (Real.sqrt (2 * A)) h21d
  have hPNhi : piReal u < (1 + ε) * (u / Real.log u) := hhi u hbu
  have hsqrt2A : Real.sqrt (2 * A) = Real.sqrt 2 * u := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) A]
  have hlog2A : Real.log (Real.sqrt (2 * A)) = Real.log (Real.sqrt 2) + Real.log u := by
    rw [hsqrt2A]
    exact Real.log_mul (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) hu.ne'
  have hdiff : piReal (Real.sqrt (2 * A)) - piReal u ≥
      (1 - ε) * (Real.sqrt (2 * A) / Real.log (Real.sqrt (2 * A))) -
        (1 + ε) * (u / Real.log u) := by
    linarith
  have hcount' :
      (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt A ≤ p)).card : ℝ) ≥
        (1 - ε) * (Real.sqrt (2 * A) / Real.log (Real.sqrt (2 * A))) -
          (1 + ε) * (u / Real.log u) := by
    exact le_trans hdiff hcount
  have hbase : (1 - ε) * (Real.sqrt (2 * A) / Real.log (Real.sqrt (2 * A))) -
        (1 + ε) * (u / Real.log u) =
      u * ((19 / 20 : ℝ) * Real.sqrt 2 / (Real.log (Real.sqrt 2) + Real.log u) -
        (21 / 20 : ℝ) / Real.log u) := by
    dsimp [ε]
    rw [hlog2A, hsqrt2A]
    field_simp [hu.ne']
    ring
  have hstuff_sq : (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt A ≤ p)).card : ℝ) ≥
      u * ((19 / 20 : ℝ) * Real.sqrt 2 / (Real.log (Real.sqrt 2) + Real.log u) -
        (21 / 20 : ℝ) / Real.log u) := by
    rwa [hbase] at hcount'
  -- the key asymptotic bound applied at w = log u
  have hkey := prime_interval_w_large (Real.log u) (by simpa [w₀] using hw)
  have hkey' : (1 / 8 : ℝ) * (u / Real.log u) ≤
      u * ((19 / 20 : ℝ) * Real.sqrt 2 / (Real.log (Real.sqrt 2) + Real.log u) -
        (21 / 20 : ℝ) / Real.log u) := by
    have hmu : (0 : ℝ) ≤ u / Real.log u := div_nonneg hu.le hlogu_pos.le
    have hmm := mul_le_mul_of_nonneg_right hkey hmu
    have hrhs : ((19 / 20 : ℝ) * Real.sqrt 2 * Real.log u /
          (Real.log (Real.sqrt 2) + Real.log u) - (21 / 20 : ℝ)) * (u / Real.log u) =
        u * ((19 / 20 : ℝ) * Real.sqrt 2 / (Real.log (Real.sqrt 2) + Real.log u) -
          (21 / 20 : ℝ) / Real.log u) := by
      have hl : Real.log u ≠ 0 := ne_of_gt hlogu_pos
      field_simp [hu.ne', hl]
    rw [hrhs] at hmm
    exact hmm
  have htarget : (1 / 8 : ℝ) * (u / Real.log u) ≤
      (((Finset.Iic ⌊Real.sqrt (2 * A)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt A ≤ p)).card : ℝ) := by
    exact le_trans hkey' hstuff_sq
  have hsc : (1 / 4 : ℝ) * Real.sqrt A / Real.log A ≤ (1 / 8 : ℝ) * (u / Real.log u) := by
    have hlogu_ne : Real.log u ≠ 0 := ne_of_gt hlogu_pos
    have heq : (1 / 4 : ℝ) * Real.sqrt A / Real.log A = (1 / 8 : ℝ) * (u / Real.log u) := by
      have hden : 2 * Real.log u ≠ 0 := mul_ne_zero (by norm_num) hlogu_ne
      rw [hlogA]
      rw [show Real.sqrt A = u by rfl]
      field_simp [hu.ne', hden, hlogu_ne]
      ring
    exact heq.le
  exact le_trans hsc htarget

/-- Scaling by `α ≠ 0` on `ℝ` as a continuous linear equivalence (used to build the affine
`SchwartzMap` inside Poisson summation). -/
private noncomputable def scaleCLE (α : ℝ) (hα : α ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (α • ContinuousLinearMap.id ℝ ℝ)
    (α⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by intro x; simp; field_simp [hα])
    (by intro x; simp; field_simp [hα])

/-- The Schwartz map `t ↦ F (α·t + β)` obtained from `F` by an invertible affine change of
variable (first scale by `α`, then translate by `β/α`). -/
private noncomputable def affineSchwartz (F : SchwartzMap ℝ ℂ) (α : ℝ) (hα : α ≠ 0) (β : ℝ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.compSubConstCLM ℝ (-(β / α))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleCLE α hα) F)

/-- Evaluating the affine-composed Schwartz map: `(affineSchwartz F α hα β) t = F (α·t + β)`. -/
private lemma affineSchwartz_apply (F : SchwartzMap ℝ ℂ) (α : ℝ) (hα : α ≠ 0) (β : ℝ) (t : ℝ) :
    affineSchwartz F α hα β t = F (α * t + β) := by
  dsimp [affineSchwartz]
  simp [scaleCLE]
  field_simp [hα]

/-- Change of variables in the Lebesgue integral on `ℝ`: for `a > 0`,
`∫ x, G (a·x + b) = a⁻¹ · ∫ y, G y`. -/
private lemma integral_comp_affine {G : ℝ → ℂ} (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, G (a * x + b) = a⁻¹ • ∫ y : ℝ, G y := by
  have h1 : ∫ x : ℝ, G (a * x + b) = |a⁻¹| • ∫ y : ℝ, G (y + b) := by
    simpa [mul_comm a, add_comm] using
      (MeasureTheory.Measure.integral_comp_mul_left (g := fun y : ℝ => G (y + b)) a)
  rw [h1]
  have htr : (∫ y : ℝ, G (y + b)) = ∫ y : ℝ, G y := by
    simpa [add_comm] using
      (MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume) (f := G) b)
  rw [htr]
  have habs : |a⁻¹| = a⁻¹ := by rw [abs_of_pos (inv_pos.mpr ha)]
  simp [habs]

/-- The integers congruent to `b` modulo `q` form one coset, bijective with `ℤ` via
`n ↦ b + q n`. -/
private def residEquiv (b : ℤ) (q : ℕ) (hq : 1 ≤ q) : ℤ ≃ {r : ℤ // r ≡ b [ZMOD q]} where
  toFun := fun n => ⟨b + (q : ℤ) * n, by
    rw [Int.modEq_iff_dvd]
    rw [show b - (b + (q : ℤ) * n) = -((q : ℤ) * n) by ring]
    exact dvd_neg.mpr (dvd_mul_right (q : ℤ) n)⟩
  invFun := fun r => (r.1 - b) / (q : ℤ)
  left_inv := by
    intro n
    change ((b + (q : ℤ) * n : ℤ) - b) / (q : ℤ) = n
    rw [show b + (q : ℤ) * n - b = (q : ℤ) * n by ring]
    rw [mul_comm (q : ℤ) n]
    exact Int.mul_ediv_cancel n (by omega : (q : ℤ) ≠ 0)
  right_inv := by
    intro r
    apply Subtype.ext
    have hdiv : (q : ℤ) ∣ b - r.1 := Int.modEq_iff_dvd.mp r.2
    rcases hdiv with ⟨m, hm⟩
    have hdiv' : (q : ℤ) ∣ r.1 - b := ⟨-m, by
      calc
        r.1 - b = -(b - r.1) := by ring
        _ = -((q : ℤ) * m) := by rw [hm]
        _ = (q : ℤ) * (-m) := by ring⟩
    calc
      b + (q : ℤ) * ((r.1 - b) / (q : ℤ)) = b + ((r.1 - b) / (q : ℤ)) * (q : ℤ) := by rw [mul_comm]
      _ = b + (r.1 - b) := by rw [Int.ediv_mul_cancel hdiv']
      _ = r.1 := by ring

/-- The Fourier transform of an affine-composed Schwartz function. If `h t = F (α·t + β)` (with
`α > 0`) then `(𝓕 h) k = α⁻¹ e^{2πikβ/α} ℱ₂(F)(k/α)`. -/
private lemma fourier_affine_coe (F : SchwartzMap ℝ ℂ) (α : ℝ) (hαpos : 0 < α) (β : ℝ)
    (h : SchwartzMap ℝ ℂ) (hh : ∀ t : ℝ, h t = F (α * t + β)) (k : ℝ) :
    FourierTransform.fourier h k =
      ((α⁻¹ : ℝ) •
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (β : ℂ) / (α : ℂ)) *
          arithmeticFourier F (k / α))) := by
  have hαne : α ≠ 0 := ne_of_gt hαpos
  let G : ℝ → ℂ := fun u => Complex.exp (↑(-2 * Real.pi * (k / α) * u) * Complex.I) • F u
  let e : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (β : ℂ) / (α : ℂ))
  rw [SchwartzMap.fourier_coe]
  rw [Real.fourier_real_eq_integral_exp_smul (f := (fun t : ℝ => h t)) (w := k)]
  have hpoint : ∀ t : ℝ,
      Complex.exp (↑(-2 * Real.pi * t * k) * Complex.I) • h t = e • G (α * t + β) := by
    intro t
    rw [hh]
    dsimp [G, e]
    rw [← mul_assoc]
    rw [← Complex.exp_add]
    congr 1
    congr 1
    norm_num [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div]
    field_simp [hαne]
    ring
  have hfin : (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * k) * Complex.I) • h t)
      = (α⁻¹ : ℝ) • (e * ∫ u : ℝ, G u) := by
    calc
      (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * k) * Complex.I) • h t)
          = ∫ t : ℝ, e • G (α * t + β) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [MeasureTheory.ae_of_all _ (fun t : ℝ => (hpoint t).symm)] with t ht
            exact ht.symm
      _ = e • (∫ t : ℝ, G (α * t + β)) := by rw [MeasureTheory.integral_smul]
      _ = e • ((α⁻¹ : ℝ) • (∫ u : ℝ, G u)) := by rw [integral_comp_affine (G := G) α hαpos β]
      _ = (α⁻¹ : ℝ) • (e • (∫ u : ℝ, G u)) := by rw [smul_comm]
      _ = (α⁻¹ : ℝ) • (e * (∫ u : ℝ, G u)) := by simp [smul_eq_mul]
      _ = (α⁻¹ : ℝ) • (e * ∫ u : ℝ, G u) := by rfl
  rw [hfin]
  congr 1
  congr 1
  dsimp [G, arithmeticFourier]
  apply MeasureTheory.integral_congr_ae
  refine MeasureTheory.ae_of_all MeasureTheory.volume ?_
  intro u
  dsimp
  rw [mul_comm]
  congr 1
  congr 1
  norm_num [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub]
  ring

/-- Ordinary Poisson summation on one residue class: for a Schwartz function `F : ℝ → ℂ`,
an integer `b`, `q ≥ 1` and `X > 0`,
`∑_{r ≡ b (q)} F(r/X) = (X/q) ∑_{k ∈ ℤ} e^{2π i k b/q} ℱ₂(F)(k X/q)`. -/
theorem poisson_sum_residue_class (F : SchwartzMap ℝ ℂ) (b : ℤ) {q : ℕ} (hq : 1 ≤ q) {X : ℝ}
    (hX : 0 < X) :
    ∑' r : {r : ℤ // r ≡ b [ZMOD q]}, F ((r.1 : ℝ) / X) =
      ((X / q : ℝ) : ℂ) * ∑' k : ℤ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (q : ℂ)) *
          arithmeticFourier F ((k : ℝ) * X / q) := by
  have hXne : X ≠ 0 := ne_of_gt hX
  have hqne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℕ)<1) hq))
  let α : ℝ := (q : ℝ) / X
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hαne : α ≠ 0 := ne_of_gt hαpos
  let β : ℝ := (b : ℝ) / X
  let h : SchwartzMap ℝ ℂ := affineSchwartz F α hαne β
  have hh : ∀ t : ℝ, h t = F (α * t + β) := affineSchwartz_apply F α hαne β
  have hLHS : (∑' r : {r : ℤ // r ≡ b [ZMOD q]}, F ((r.1 : ℝ) / X)) = ∑' n : ℤ, h (n : ℝ) := by
    rw [← Equiv.tsum_eq (residEquiv b q hq)
      (fun r : {r : ℤ // r ≡ b [ZMOD q]} => F ((r.1 : ℝ) / X))]
    apply tsum_congr
    intro n
    rw [show ((residEquiv b q hq n) : {r : ℤ // r ≡ b [ZMOD q]}).1 = (b : ℤ) + (q : ℤ) * n by rfl]
    rw [hh]
    dsimp [α, β]
    congr 1
    norm_num [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast]
    ring
  rw [hLHS]
  have hPS : (∑' n : ℤ, h (n : ℝ)) = ∑' k : ℤ, FourierTransform.fourier h (k : ℝ) := by
    simpa [fourier] using (SchwartzMap.tsum_eq_tsum_fourier h (0 : ℝ))
  rw [hPS]
  have hpo : ∀ k : ℤ, FourierTransform.fourier h (k : ℝ) =
      ((X / q : ℝ) : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (q : ℂ)) *
          arithmeticFourier F ((k : ℝ) * X / q)) := by
    intro k
    have hk := fourier_affine_coe F α hαpos β h hh (k : ℝ)
    rw [hk]
    have hαinv : (α⁻¹ : ℝ) = (X : ℝ) / (q : ℝ) := by dsimp [α]; field_simp [hXne, hqne]
    have hscalar : ∀ z : ℂ, (α⁻¹ : ℝ) • z = ((X / q : ℝ) : ℂ) * z := by
      intro z; rw [hαinv]; norm_num [Complex.ofReal_div, Complex.ofReal_mul]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * (β : ℂ) / (α : ℂ)) =
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (q : ℂ)) := by
      congr 1
      dsimp [α, β]
      norm_num [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_intCast]
      field_simp [hXne]
    have harith : arithmeticFourier F ((k : ℝ) / α) =
        arithmeticFourier F ((k : ℝ) * (X : ℝ) / (q : ℝ)) := by
      congr 1
      dsimp [α]
      field_simp [hXne, hqne]
    rw [hscalar, hexp, harith]
  calc
    (∑' k : ℤ, FourierTransform.fourier h (k : ℝ))
        = ((X / q : ℝ) : ℂ) * ∑' k : ℤ,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (q : ℂ)) *
              arithmeticFourier F ((k : ℝ) * X / q) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          rw [hpo k]



end AnalyticRankExpDecay

end
