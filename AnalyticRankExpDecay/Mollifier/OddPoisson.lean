module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.QuadraticFourier
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.NumberTheory.Quadratic.GaussSums
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.Twists.GaussTable

/-!
# The odd Poisson formula and the collapsed Gauss sum

Two Gauss-sum computations of the full finite-mollifier mean square. The *odd Poisson formula*
expresses a smoothed sum of `χ_{8r}(m)` over odd `r` through the quadratic Gauss sums `G_k(m)`
and the quadratic Poisson transform `F̃`: Poisson summation over `ℤ` after splitting `r` into
residue classes modulo `2m`, where the sum over the odd classes is `(-1)^k τ_k(m)`. The
*collapsed Gauss sum* evaluates `G_k(ℓ)` for odd `ℓ = m b²`, `m` squarefree, prime by prime
from the local Gauss table (a consequence of the Ramanujan–Petersson hypothesis, which supplies
the table here).

## Main results

* `tsum_odd_quadraticCharacter_eq_poisson`: for odd `m`, `D > 0` and `F ∈ C_c^∞(ℝ)`,
  `∑_{r odd} χ_{8r}(m) F(r/D) = (D/2m) ∑_k (-1)^k G_k(m) F̃(kD/2m)`.
* `quadraticGauss_mul_sq_eq`: `G_k(m b²) = d₀ √m (c/m) (t/m) c_c(t)` when `k = d₀ t`, and `0`
  when `d₀ ∤ k`, where `c = rad(b)/(rad(b), m)` and `d₀ = b²/c`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
* K. Soundararajan, *Nonvanishing of quadratic Dirichlet L-functions at s = 1/2*, Ann. of Math. (2)
  152 (2000), 447–488, Lemma 2.6 and its proof, pp. 458–459.
* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.3.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The odd Poisson formula: the finite Gauss computation -/

private theorem sum_zmod_val_eq_sum_range (q : ℕ) [NeZero q] (H : ℕ → ℂ) :
    ∑ c : ZMod q, H c.val = ∑ b ∈ Finset.range q, H b := by
  refine Finset.sum_nbij' (fun c => c.val) (fun b => (b : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_range.mpr (ZMod.val_lt c)
  · intro b _
    exact Finset.mem_univ _
  · intro c _
    simp
  · intro b hb
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
  · intro c _
    rfl

private theorem sum_range_two_mul (H : ℕ → ℂ) (n : ℕ) :
    ∑ b ∈ Finset.range (2 * n), H b = ∑ c ∈ Finset.range n, (H (2 * c) + H (2 * c + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

private theorem neg_one_zpow_neg' (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow]
  simp

/-- The Gauss factor of the odd Poisson formula: summing the quadratic weights `χ_{8b}(m)` of the
odd residues `b` modulo `2m` against the additive character gives `(-1)^k τ_k(m)`. -/
private theorem oddPoisson_gaussFactor (m : ℕ) [NeZero (2 * m)] (hm : Odd m) (k : ℤ) :
    ∑ c : ZMod (2 * m), (if Odd c.val then quadraticCharacter (8 * ((c.val : ℕ) : ℤ)) (m : ℤ)
        else 0) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((c.val : ℕ) : ℤ) : ℂ) /
        (((2 * m : ℕ)) : ℂ)) =
      (-1 : ℂ) ^ k * quadraticGaussTau k m := by
  obtain ⟨j, hj⟩ := hm
  set s : ℤ := (j : ℤ) + 1 with hs_def
  have hs : 2 * s = (m : ℤ) + 1 := by rw [hs_def, hj]; push_cast; ring
  have hmC : (m : ℂ) ≠ 0 := by rw [hj]; exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hm' : Odd m := ⟨j, hj⟩
  rw [sum_zmod_val_eq_sum_range (2 * m) (fun b => (if Odd b then
      quadraticCharacter (8 * ((b : ℕ) : ℤ)) (m : ℤ) else 0) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((b : ℕ) : ℤ) : ℂ) /
        (((2 * m : ℕ)) : ℂ))), sum_range_two_mul, ← quadraticGaussTau_eq_sum_shift k hm' s,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h16 : quadraticCharacter 16 (m : ℤ) = 1 := by
    rw [quadraticCharacter_natCast_eq_jacobiSym _ hm', show (16 : ℤ) = 4 ^ 2 by norm_num,
      jacobiSym.sq_one']
    · simp
    · have : Nat.Coprime 4 m := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hm')
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact this
  have hodd : Odd (2 * c + 1) := odd_two_mul_add_one c
  have heven : ¬ Odd (2 * c) := by simp
  rw [ite_eq_right heven, zero_mul, zero_add, ite_eq_left hodd]
  unfold gaussTauTerm
  have hchi : quadraticCharacter (8 * (((2 * c + 1 : ℕ)) : ℤ)) (m : ℤ) =
      quadraticCharacter ((c : ℤ) + s) (m : ℤ) := by
    rw [quadraticCharacter_natCast_modEq hm' (show 8 * (((2 * c + 1 : ℕ)) : ℤ) ≡
        16 * ((c : ℤ) + s) [ZMOD m] from ?_),
      quadraticCharacter_natCast_mul_left _ _ hm', h16, one_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨8, by push_cast; linarith⟩
  rw [hchi]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((((2 * c + 1 : ℕ)) : ℤ) : ℂ) /
        (((2 * m : ℕ)) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((c : ℤ) + s : ℤ) : ℂ) * (k : ℂ) / (m : ℂ) +
        ((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hsC : 2 * (s : ℂ) = (m : ℂ) + 1 := by exact_mod_cast hs
    push_cast
    field_simp
    linear_combination (-(k : ℂ)) * hsC
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_neg']
  ring

/-- **Odd Poisson formula**. For odd `m ≥ 1`, `D > 0` and smooth
compactly
supported `F`,
`∑_{r odd} χ_{8r}(m) F(r/D) = (D/(2m)) ∑_{k ∈ ℤ} (-1)^k G_k(m) F̃(kD/(2m))`,
where `r` runs over the odd integers and `F̃` is the quadratic Poisson transform. -/
theorem tsum_odd_quadraticCharacter_eq_poisson (m : ℕ) (hm : Odd m) (D : ℝ) (hD : 0 < D) (F : ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    ∑' r : ℤ, (if Odd r then quadraticCharacter (8 * r) (m : ℤ) * F ((r : ℝ) / D) else 0) =
      ((D : ℂ) / (2 * (m : ℂ))) *
        ∑' k : ℤ, (-1 : ℂ) ^ k * quadraticGauss k m *
          quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ))) := by
  classical
  have : NeZero (2 * m) := ⟨by have := hm.pos; omega⟩
  have hq : 1 ≤ 2 * m := by have := hm.pos; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm.pos
  let Fs : SchwartzMap ℝ ℂ := hFc.toSchwartzMap hF
  have hFs : (⇑Fs : ℝ → ℂ) = F := funext (HasCompactSupport.toSchwartzMap_toFun hFc hF)
  let w : ZMod (2 * m) → ℂ := fun c =>
    if Odd c.val then quadraticCharacter (8 * ((c.val : ℕ) : ℤ)) (m : ℤ) else 0
  let A : ℤ → ℂ := fun k => arithmeticFourier F ((k : ℝ) * D / (2 * (m : ℝ)))
  let E : ZMod (2 * m) → ℤ → ℂ := fun c k =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((c.val : ℕ) : ℤ) : ℂ) /
      (((2 * m : ℕ)) : ℂ))
  -- summability on both sides
  have hA : Summable A := by
    have := summable_schwartz_mul_int (FourierTransform.fourier Fs) (c := D / (2 * (m : ℝ)))
      (by positivity)
    refine this.congr fun k => ?_
    simp only [A, SchwartzMap.fourier_coe, hFs, arithmeticFourier_eq_fourier]
    ring_nf
  have hnormE : ∀ c k, ‖E c k‖ = 1 := by
    intro c k
    simp only [E]
    have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((c.val : ℕ) : ℤ) : ℂ) /
        (((2 * m : ℕ)) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * (c.val : ℝ) / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hEA : ∀ c, Summable (fun k => E c k * A k) := fun c =>
    Summable.of_norm_bounded hA.norm fun k => by rw [norm_mul, hnormE, one_mul]
  have hsF : Summable (fun r : ℤ => F ((r : ℝ) / D)) := by
    have := summable_schwartz_mul_int Fs (c := D⁻¹) (inv_ne_zero hD.ne')
    simpa only [hFs, div_eq_mul_inv] using this
  let f : ℤ → ℂ := fun r =>
    if Odd r then quadraticCharacter (8 * r) (m : ℤ) * F ((r : ℝ) / D) else 0
  have hf : Summable f := by
    refine Summable.of_norm_bounded hsF.norm fun r => ?_
    simp only [f]
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_quadraticCharacter_le_one _ _)
    · simp
  -- the sum over one residue class modulo `2m`
  have hclass : ∀ c : ZMod (2 * m),
      ∑' r : ((Int.cast : ℤ → ZMod (2 * m)) ⁻¹' {c}), f r =
        w c * (((D / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) * ∑' k : ℤ, E c k * A k) := by
    intro c
    let e : ((Int.cast : ℤ → ZMod (2 * m)) ⁻¹' {c}) ≃
        {r : ℤ // r ≡ ((c.val : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)]} :=
      Equiv.subtypeEquivRight (fun r => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [← ZMod.intCast_eq_intCast_iff]
        simp)
    rw [← e.symm.tsum_eq]
    have hval : ∀ y : {r : ℤ // r ≡ ((c.val : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)]},
        f (e.symm y) = w c * Fs ((y.1 : ℝ) / D) := by
      intro y
      have hy : y.1 ≡ ((c.val : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := y.2
      have h2 : y.1 % 2 = ((c.val : ℕ) : ℤ) % 2 :=
        Int.ModEq.of_dvd ⟨(m : ℤ), by push_cast; ring⟩ hy
      have hmod : y.1 ≡ ((c.val : ℕ) : ℤ) [ZMOD m] :=
        Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hy
      have hodd : Odd y.1 ↔ Odd c.val := by
        rw [Int.odd_iff, Nat.odd_iff]
        omega
      have hchi : quadraticCharacter (8 * y.1) (m : ℤ) =
          quadraticCharacter (8 * ((c.val : ℕ) : ℤ)) (m : ℤ) :=
        quadraticCharacter_natCast_modEq hm (hmod.mul_left 8)
      change f y.1 = _
      simp only [f, w, hFs]
      by_cases hc : Odd c.val
      · rw [ite_eq_left (hodd.mpr hc), ite_eq_left hc, hchi]
      · rw [ite_eq_right (fun h => hc (hodd.mp h)), ite_eq_right hc, zero_mul]
    simp_rw [hval]
    rw [tsum_mul_left, poisson_sum_residue_class Fs ((c.val : ℕ) : ℤ) hq hD]
    congr 2
    refine tsum_congr fun k => ?_
    simp only [E, A, hFs]
    congr 2
    push_cast
    ring
  -- assemble the left side
  have hLHS : ∑' r : ℤ, (if Odd r then quadraticCharacter (8 * r) (m : ℤ) * F ((r : ℝ) / D)
        else 0) =
      ((D : ℂ) / (2 * (m : ℂ))) * ∑' k : ℤ, (-1 : ℂ) ^ k * quadraticGaussTau k m * A k := by
    change ∑' r, f r = _
    rw [← (hf.hasSum.tsum_fiberwise (Int.cast : ℤ → ZMod (2 * m))).tsum_eq, tsum_fintype]
    simp_rw [hclass]
    have hX : (((D / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ)) = (D : ℂ) / (2 * (m : ℂ)) := by push_cast; ring
    rw [hX]
    calc ∑ c : ZMod (2 * m), w c * ((D : ℂ) / (2 * (m : ℂ)) * ∑' k : ℤ, E c k * A k)
        = (D : ℂ) / (2 * (m : ℂ)) * ∑ c : ZMod (2 * m), ∑' k : ℤ, w c * (E c k * A k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [tsum_mul_left]
          ring
      _ = (D : ℂ) / (2 * (m : ℂ)) * ∑' k : ℤ, ∑ c : ZMod (2 * m), w c * (E c k * A k) := by
          rw [Summable.tsum_finsetSum fun c _ => (hEA c).mul_left (w c)]
      _ = _ := by
          congr 1
          refine tsum_congr fun k => ?_
          rw [← oddPoisson_gaussFactor m hm k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [w, E]
          ring
  rw [hLHS]
  congr 1
  -- normalization of the Gauss sums and of the transform
  let ε : ℂ := quadraticCharacter (-1) (m : ℤ)
  have hε : ε * ε = 1 := by
    simp only [ε]
    rw [← quadraticCharacter_natCast_mul_left _ _ hm, quadraticCharacter_natCast_eq_jacobiSym _ hm]
    simp
  let T : ℤ → ℂ := fun k => (-1 : ℂ) ^ k * quadraticGaussTau k m * A k
  let B : ℤ → ℂ := fun k => (-1 : ℂ) ^ k * quadraticGaussTau k m *
    arithmeticFourier F (-((k : ℝ) * D / (2 * (m : ℝ))))
  have hT : Summable T := by
    refine Summable.of_norm_bounded (hA.norm.mul_left (m : ℝ)) fun k => ?_
    simp only [T, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_quadraticGaussTau_le k) (norm_nonneg _)
  have href : ∀ k, B k = ε * T (-k) := by
    intro k
    simp only [B, T, A, ε]
    rw [neg_one_zpow_neg', quadraticGaussTau_neg k hm]
    have : ((-k : ℤ) : ℝ) * D / (2 * (m : ℝ)) = -((k : ℝ) * D / (2 * (m : ℝ))) := by
      push_cast; ring
    rw [this]
    linear_combination (-((-1 : ℂ) ^ k * quadraticGaussTau k m *
      arithmeticFourier F (-((k : ℝ) * D / (2 * (m : ℝ)))))) * hε
  have hB : Summable B := by
    have : Summable (fun k => ε * T (-k)) :=
      (hT.comp_injective neg_injective).mul_left ε
    exact this.congr fun k => (href k).symm
  have hsumB : ∑' k, B k = ε * ∑' k, T k := by
    simp_rw [href]
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.neg ℤ).tsum_eq T
  have hterm : ∀ k : ℤ, (-1 : ℂ) ^ k * quadraticGauss k m *
      quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ))) =
      gaussNormalizer m * (((1 + Complex.I) / 2) * T k + ((1 - Complex.I) / 2) * B k) := by
    intro k
    rw [← hFs, quadraticPoissonTransform_eq Fs Fs.integrable]
    simp only [T, B, A, quadraticGauss, hFs]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, (hT.mul_left _).tsum_add (hB.mul_left _), tsum_mul_left, tsum_mul_left,
    hsumB]
  have hnorm : gaussNormalizer m * (((1 + Complex.I) / 2) + ((1 - Complex.I) / 2) * ε) = 1 := by
    unfold gaussNormalizer
    change ((1 - Complex.I) / 2 + ε * ((1 + Complex.I) / 2)) * _ = _
    linear_combination (1 / 2 : ℂ) * hε + (-(1 : ℂ) / 4 + ε / 2 - ε * ε / 4) * Complex.I_sq
  change ∑' k, T k = _
  linear_combination (-(∑' k, T k)) * hnorm

/-! ### The collapsed Gauss sum: local computation -/

/-- `G_k(ℓ) = ∏_{p^e ∥ ℓ} G_k(p^e)` for odd `ℓ`. -/
private theorem quadraticGauss_eq_prod_primeFactors (k : ℤ) {ℓ : ℕ} (hℓ : Odd ℓ) :
    quadraticGauss k ℓ = ∏ p ∈ ℓ.primeFactors, quadraticGauss k (p ^ ℓ.factorization p) := by
  classical
  let f : ℕ → ℂ := fun n => if Odd n then quadraticGauss k n else 0
  have hmult : ∀ x y : ℕ, Nat.Coprime x y → f (x * y) = f x * f y := by
    intro x y hxy
    simp only [f]
    by_cases hx : Odd x
    · by_cases hy : Odd y
      · rw [ite_eq_left (hx.mul hy), ite_eq_left hx, ite_eq_left hy,
          quadraticGauss_mul_of_coprime k x y hx hy hxy]
      · rw [ite_eq_right (fun h => hy (Nat.odd_mul.mp h).2), ite_eq_right hy, mul_zero]
    · rw [ite_eq_right (fun h => hx (Nat.odd_mul.mp h).1), ite_eq_right hx, zero_mul]
  have hf1 : f 1 = 1 := by simp only [f, ite_eq_left odd_one, quadraticGauss_one]
  have := Nat.multiplicative_factorization f hmult hf1 hℓ.pos.ne'
  simp only [f, ite_eq_left hℓ] at this
  rw [this, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpodd : Odd p := hℓ.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  rw [ite_eq_left hpodd.pow]

/-- The local value of a collapsed Gauss sum. Here `e ≥ 1` is the exponent of `p` in `ℓ`,
`p^{e-1} ∥ d₀`, `p ∣ m` exactly when `e` is odd, `k = d₀ t`, and `(d₀ p^{1-e} / p) = (c/p)` when
`e` is odd. -/
private theorem quadraticGauss_prime_pow_collapsed {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {e d₀ c : ℕ}
    (he : 1 ≤ e) (hd₀ : p ^ (e - 1) ∣ d₀) (hd₀' : ¬ p ^ e ∣ d₀) (q : Prop) [Decidable q]
    (hq : q ↔ ¬ Even e)
    (hJ : q → jacobiSym ((d₀ / p ^ (e - 1) : ℕ) : ℤ) p = jacobiSym (c : ℤ) p) (t : ℤ) :
    quadraticGauss ((d₀ : ℤ) * t) (p ^ e) =
      ((p : ℂ) ^ (e - 1)) *
        (if q then ((Real.sqrt p : ℝ) : ℂ) * ((jacobiSym (c : ℤ) p : ℤ) : ℂ) *
          ((jacobiSym t p : ℤ) : ℂ)
        else if p ∣ t.natAbs then ((p : ℂ) - 1) else -1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hJp : ∀ x : ℤ, quadraticCharacter x (p : ℤ) = ((jacobiSym x p : ℤ) : ℂ) :=
    fun x => quadraticCharacter_natCast_eq_jacobiSym x hpodd
  have htot : ((Nat.totient (p ^ e) : ℕ) : ℂ) = (p : ℂ) ^ (e - 1) * ((p : ℂ) - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_le, Nat.cast_one]
  have hJ0 : ∀ x : ℤ, (p : ℤ) ∣ x → jacobiSym x p = 0 := by
    intro x hx
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_zero_iff p x).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx)
  have hpe : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  have hd0 : d₀ ≠ 0 := by rintro rfl; exact hd₀' (dvd_zero _)
  obtain ⟨d₁, hd₁⟩ := hd₀
  have hpd₁ : ¬ p ∣ d₁ := by
    rintro ⟨u, rfl⟩
    exact hd₀' ⟨u, by rw [hd₁, hpe]; ring⟩
  have hd₁' : d₀ / p ^ (e - 1) = d₁ := by
    rw [hd₁, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [hd₁'] at hJ
  by_cases ht0 : t = 0
  · -- `k = 0`
    subst ht0
    rw [mul_zero, quadraticGauss_zero_prime_pow p hp hp2 e he]
    by_cases hqe : q
    · have hodd : ¬ Even e := hq.mp hqe
      rw [ite_eq_right hodd, ite_eq_left hqe, hJ0 0 (dvd_zero _)]
      simp
    · have hev : Even e := not_not.mp (fun h => hqe (hq.mpr h))
      rw [ite_eq_left hev, ite_eq_right hqe, ite_eq_left (by simp), htot]
  · have hk0 : (d₀ : ℤ) * t ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hd0) ht0
    by_cases hpt : p ∣ t.natAbs
    · -- `p^e ∣ k`: the valuation of `k` is at least `e`
      set a := ((d₀ : ℤ) * t).natAbs.factorization p with ha
      have hdvd : p ^ e ∣ ((d₀ : ℤ) * t).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, hd₁, hpe]
        exact mul_dvd_mul (dvd_mul_right _ _) hpt
      have hea : e ≤ a := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hk0)).mp hdvd
      have h1 : (p : ℤ) ^ a ∣ (d₀ : ℤ) * t := by
        rw [← Int.natCast_pow, Int.natCast_dvd]
        exact Nat.ordProj_dvd _ _
      have h2 : ¬ (p : ℤ) ^ (a + 1) ∣ (d₀ : ℤ) * t := by
        rw [← Int.natCast_pow, Int.natCast_dvd]
        exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hk0) hp
      rw [quadraticGauss_prime_pow_eq p hp hp2 _ e he a h1 h2, ite_eq_left hea, ite_eq_left hpt]
      by_cases hqe : q
      · have hodd : ¬ Even e := hq.mp hqe
        rw [ite_eq_right hodd, ite_eq_left hqe, hJ0 t (Int.natCast_dvd.mpr hpt)]
        simp
      · have hev : Even e := not_not.mp (fun h => hqe (hq.mpr h))
        rw [ite_eq_left hev, ite_eq_right hqe, htot]
    · -- `p^{e-1} ∥ k`
      have h1 : (p : ℤ) ^ (e - 1) ∣ (d₀ : ℤ) * t := ⟨d₁ * t, by rw [hd₁]; push_cast; ring⟩
      have h2 : ¬ (p : ℤ) ^ (e - 1 + 1) ∣ (d₀ : ℤ) * t := by
        rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, hd₁,
          pow_succ, mul_assoc]
        intro h
        have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h
        rcases (Nat.Prime.dvd_mul hp).mp this with h' | h'
        · exact hpd₁ h'
        · exact hpt h'
      rw [quadraticGauss_prime_pow_eq p hp hp2 _ e he (e - 1) h1 h2, ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right hpt]
      by_cases hqe : q
      · have hodd : ¬ Even e := hq.mp hqe
        rw [ite_eq_right hodd, ite_eq_left hqe]
        have hdiv : (d₀ : ℤ) * t / (p : ℤ) ^ (e - 1) = (d₁ : ℤ) * t := by
          rw [hd₁]
          push_cast
          rw [mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
        rw [hdiv, hJp, jacobiSym.mul_left, hJ (hqe)]
        push_cast
        ring
      · have hev : Even e := not_not.mp (fun h => hqe (hq.mpr h))
        rw [ite_eq_left hev, ite_eq_right hqe]
        ring

/-- **The collapsed Gauss sum**. For odd `ℓ = m b²` with `m`
squarefree, `c = rad(b) / (rad(b), m)` and `d₀ = b² / c`,
`G_k(ℓ) = d₀ √m (c/m) (t/m) c_c(t)` if `k = d₀ t`, and `G_k(ℓ) = 0` if `d₀ ∤ k`.
Here `(·/m)` is the Jacobi symbol and `c_c(t)` is `squarefreeRamanujanFactor c |t|` (it depends
only on which primes of `c` divide `t`). -/
theorem quadraticGauss_mul_sq_eq (m b : ℕ) (hm : Squarefree m)
    (hℓ : Odd (m * b ^ 2)) (c d₀ : ℕ) (hc : c = natRadical b / Nat.gcd (natRadical b) m)
    (hd₀ : d₀ = b ^ 2 / c) (k : ℤ) :
    (∀ t : ℤ, k = (d₀ : ℤ) * t →
      quadraticGauss k (m * b ^ 2) =
        (d₀ : ℂ) * ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((jacobiSym (c : ℤ) m : ℤ) : ℂ) *
          ((jacobiSym t m : ℤ) : ℂ) * ((squarefreeRamanujanFactor c t.natAbs : ℤ) : ℂ)) ∧
    (¬ (d₀ : ℤ) ∣ k → quadraticGauss k (m * b ^ 2) = 0) := by
  classical
  set ℓ := m * b ^ 2 with hℓ_def
  set P := ℓ.primeFactors with hP
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hm0 : m ≠ 0 := hm.ne_zero
  have hb0 : b ≠ 0 := by rintro rfl; simp [ℓ] at hℓ0
  set R := natRadical b with hR
  have hRb : R ∣ b := (Nat.prod_primeFactors_dvd b : natRadical b ∣ b)
  have hRsq : Squarefree R := (Nat.squarefree_prod_primeFactors b : Squarefree (natRadical b))
  set g := Nat.gcd R m with hg
  have hcg : c * g = R := by rw [hc]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hcR : c ∣ R := ⟨g, hcg.symm⟩
  have hcsq : Squarefree c := hRsq.squarefree_of_dvd hcR
  have hc0 : c ≠ 0 := hcsq.ne_zero
  have hpc : ∀ p : ℕ, p.Prime → (p ∣ c ↔ p ∣ b ∧ ¬ p ∣ m) := by
    intro p hp
    constructor
    · intro hpc
      refine ⟨hpc.trans (hcR.trans hRb), fun hpm => ?_⟩
      have hpg : p ∣ g := Nat.dvd_gcd (hpc.trans hcR) hpm
      have := hRsq p (hcg ▸ Nat.mul_dvd_mul hpc hpg)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
    · rintro ⟨hpb, hpm⟩
      have hpR : p ∣ R := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
      rw [← hcg] at hpR
      rcases (Nat.Prime.dvd_mul hp).mp hpR with h | h
      · exact h
      · exact absurd (h.trans (Nat.gcd_dvd_right _ _)) hpm
  have hcb2 : c ∣ b ^ 2 := hcR.trans (hRb.trans (dvd_pow_self b two_ne_zero))
  have hd0c : d₀ * c = b ^ 2 := by rw [hd₀]; exact Nat.div_mul_cancel hcb2
  have hd00 : d₀ ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hd0c
    exact pow_ne_zero 2 hb0 hd0c.symm
  have hsqfac : ∀ {n : ℕ}, Squarefree n → ∀ p : ℕ, p.Prime →
      n.factorization p = if p ∣ n then 1 else 0 := by
    intro n hn p hp
    split_ifs with h
    · exact le_antisymm (Squarefree.natFactorization_le_one p hn)
        ((hp.dvd_iff_one_le_factorization hn.ne_zero).mp h)
    · exact Nat.factorization_eq_zero_of_not_dvd h
  have hfacℓ : ∀ p, ℓ.factorization p = m.factorization p + 2 * b.factorization p := by
    intro p
    rw [hℓ_def, Nat.factorization_mul hm0 (pow_ne_zero 2 hb0), Nat.factorization_pow]
    simp
  have hfacd : ∀ p, d₀.factorization p + c.factorization p = 2 * b.factorization p := by
    intro p
    have := congrArg (fun n => n.factorization p) hd0c
    simp only [Nat.factorization_mul hd00 hc0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have hkey : ∀ p ∈ P, d₀.factorization p = ℓ.factorization p - 1 ∧
      1 ≤ ℓ.factorization p ∧ (p ∣ m ↔ ¬ Even (ℓ.factorization p)) := by
    intro p hpP
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpℓ : p ∣ ℓ := Nat.dvd_of_mem_primeFactors hpP
    have h1 := hfacℓ p
    have h2 := hfacd p
    rw [hsqfac hm p hp] at h1
    rw [hsqfac hcsq p hp] at h2
    by_cases hpm : p ∣ m
    · rw [ite_eq_left hpm] at h1
      rw [ite_eq_right (fun h => ((hpc p hp).mp h).2 hpm)] at h2
      refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => hpm⟩⟩
      rw [h1, Nat.not_even_iff_odd]
      exact ⟨b.factorization p, by ring⟩
    · rw [ite_eq_right hpm] at h1
      have hpb : p ∣ b := by
        rcases (Nat.Prime.dvd_mul hp).mp hpℓ with h | h
        · exact absurd h hpm
        · exact hp.dvd_of_dvd_pow h
      have hβ : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hpb
      rw [ite_eq_left ((hpc p hp).mpr ⟨hpb, hpm⟩)] at h2
      refine ⟨by omega, by omega, ⟨fun h => absurd h hpm, fun h => absurd ?_ h⟩⟩
      rw [h1]
      exact ⟨b.factorization p, by ring⟩
  have hd0ℓ : d₀ ∣ ℓ := ⟨c * m, by rw [hℓ_def, ← hd0c]; ring⟩
  have hd0out : ∀ p, p ∉ P → d₀.factorization p = 0 := by
    intro p hp
    have : p ∉ d₀.primeFactors := fun h => hp (Nat.primeFactors_mono hd0ℓ hℓ0 h)
    rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
  have hJ : ∀ p ∈ P, p ∣ m →
      jacobiSym ((d₀ / p ^ (ℓ.factorization p - 1) : ℕ) : ℤ) p = jacobiSym (c : ℤ) p := by
    intro p hpP hpm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpc' : ¬ p ∣ c := fun h => ((hpc p hp).mp h).2 hpm
    have h2 := hfacd p
    rw [hsqfac hcsq p hp, ite_eq_right hpc', add_zero] at h2
    rw [← (hkey p hpP).1]
    set β := b.factorization p
    set d₁ := d₀ / p ^ d₀.factorization p
    set b₁ := b / p ^ β
    have hd₁ : p ^ d₀.factorization p * d₁ = d₀ := Nat.ordProj_mul_ordCompl_eq_self d₀ p
    have hb₁ : p ^ β * b₁ = b := Nat.ordProj_mul_ordCompl_eq_self b p
    have hpb₁ : ¬ p ∣ b₁ := Nat.not_dvd_ordCompl hp hb0
    have hdc : d₁ * c = b₁ ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (2 * β))
      calc p ^ (2 * β) * (d₁ * c) = (p ^ d₀.factorization p * d₁) * c := by rw [h2]; ring
        _ = (p ^ β * b₁) ^ 2 := by rw [hd₁, hb₁, hd0c]
        _ = p ^ (2 * β) * b₁ ^ 2 := by ring
    have hsq1 : ∀ x : ℕ, ¬ p ∣ x → jacobiSym ((x : ℤ) ^ 2) p = 1 := by
      intro x hx
      apply jacobiSym.sq_one'
      rw [Int.gcd_natCast_natCast]
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx).symm
    have hA : jacobiSym (d₁ : ℤ) p * jacobiSym (c : ℤ) p = 1 := by
      rw [← jacobiSym.mul_left, ← hsq1 b₁ hpb₁]
      congr 1
      exact_mod_cast hdc
    have hB : jacobiSym (c : ℤ) p * jacobiSym (c : ℤ) p = 1 := by
      rw [← jacobiSym.mul_left, ← hsq1 c hpc', sq]
    linear_combination (jacobiSym (c : ℤ) p) * hA - (jacobiSym (d₁ : ℤ) p) * hB
  have hlocal : ∀ t : ℤ, ∀ p ∈ P, quadraticGauss ((d₀ : ℤ) * t) (p ^ ℓ.factorization p) =
      ((p : ℂ) ^ (ℓ.factorization p - 1)) *
        (if p ∣ m then ((Real.sqrt p : ℝ) : ℂ) * ((jacobiSym (c : ℤ) p : ℤ) : ℂ) *
          ((jacobiSym t p : ℤ) : ℂ)
        else if p ∣ t.natAbs then ((p : ℂ) - 1) else -1) := by
    intro t p hpP
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hp2 : p ≠ 2 := fun h => by
      subst h
      exact (Nat.not_even_iff_odd.mpr hℓ) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hpP))
    obtain ⟨hk1, hk2, hk3⟩ := hkey p hpP
    have hdvd : p ^ (ℓ.factorization p - 1) ∣ d₀ := hk1 ▸ Nat.ordProj_dvd d₀ p
    have hndvd : ¬ p ^ ℓ.factorization p ∣ d₀ := by
      have := Nat.pow_succ_factorization_not_dvd hd00 hp
      rwa [hk1, show ℓ.factorization p - 1 + 1 = ℓ.factorization p by omega] at this
    exact quadraticGauss_prime_pow_collapsed hp hp2 hk2 hdvd hndvd (p ∣ m) hk3 (hJ p hpP) t
  refine ⟨fun t ht => ?_, fun hk => ?_⟩
  · -- `k = d₀ t`
    subst ht
    rw [quadraticGauss_eq_prod_primeFactors _ hℓ, Finset.prod_congr rfl (hlocal t),
        Finset.prod_mul_distrib,
      Finset.prod_ite]
    have hPm : P.filter (fun p => p ∣ m) = m.primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, hP]
      constructor
      · rintro ⟨⟨hp, -, -⟩, hpm⟩
        exact ⟨hp, hpm, hm0⟩
      · rintro ⟨hp, hpm, -⟩
        exact ⟨⟨hp, hpm.trans (Dvd.intro _ rfl), hℓ0⟩, hpm⟩
    have hPc : P.filter (fun p => ¬ p ∣ m) = c.primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, hP]
      constructor
      · rintro ⟨⟨hp, hpℓ, -⟩, hpm⟩
        have hpb : p ∣ b := by
          rcases (Nat.Prime.dvd_mul hp).mp hpℓ with h | h
          · exact absurd h hpm
          · exact hp.dvd_of_dvd_pow h
        exact ⟨hp, (hpc p hp).mpr ⟨hpb, hpm⟩, hc0⟩
      · rintro ⟨hp, hpc'', -⟩
        obtain ⟨hpb, hpm⟩ := (hpc p hp).mp hpc''
        exact ⟨⟨hp, (hpb.trans (dvd_pow_self b two_ne_zero)).trans (Dvd.intro_left _ rfl),
          hℓ0⟩, hpm⟩
    rw [hPm, hPc]
    -- the power of `p`
    have hE1 : ∏ p ∈ P, ((p : ℂ) ^ (ℓ.factorization p - 1)) = (d₀ : ℂ) := by
      have hd := Nat.prod_factorization_pow_eq_self hd00
      rw [Finsupp.prod_of_support_subset _ (show d₀.factorization.support ⊆ P from fun p h =>
          Nat.primeFactors_mono hd0ℓ hℓ0 (Nat.support_factorization d₀ ▸ h))
        (fun p e => p ^ e) (fun _ _ => pow_zero _)] at hd
      conv_rhs => rw [← hd]
      push_cast
      exact Finset.prod_congr rfl fun p hp => by rw [(hkey p hp).1]
    -- the square root and the Jacobi symbols
    have hjprod : ∀ a : ℤ, ∀ s : Finset ℕ, (∀ p ∈ s, p ≠ 0) →
        jacobiSym a (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym a p := by
      intro a s
      induction s using Finset.induction_on with
      | empty => intro; simp
      | insert q s hq ih =>
        intro hs
        rw [Finset.prod_insert hq, Finset.prod_insert hq,
          jacobiSym.mul_right' a (hs q (Finset.mem_insert_self q s))
            (Finset.prod_ne_zero_iff.mpr fun p hp => hs p (Finset.mem_insert_of_mem hp)),
          ih fun p hp => hs p (Finset.mem_insert_of_mem hp)]
    have hmprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
    have hnz : ∀ p ∈ m.primeFactors, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hE2 : ∏ p ∈ m.primeFactors, (((Real.sqrt p : ℝ) : ℂ) * ((jacobiSym (c : ℤ) p : ℤ) : ℂ) *
        ((jacobiSym t p : ℤ) : ℂ)) =
        ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((jacobiSym (c : ℤ) m : ℤ) : ℂ) *
          ((jacobiSym t m : ℤ) : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      conv_rhs => rw [← hmprod]
      rw [hjprod _ _ hnz, hjprod _ _ hnz, Nat.cast_prod,
        Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p)]
      push_cast
      rfl
    have hE3 : ∏ p ∈ c.primeFactors, (if p ∣ t.natAbs then ((p : ℂ) - 1) else -1) =
        ((squarefreeRamanujanFactor c t.natAbs : ℤ) : ℂ) := by
      unfold squarefreeRamanujanFactor
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> rfl
    rw [hE1, hE2, hE3]
    ring
  · -- `d₀ ∤ k`
    have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    have hkn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
    have hex : ∃ p ∈ P, k.natAbs.factorization p + 2 ≤ ℓ.factorization p := by
      by_contra hcon
      push Not at hcon
      apply hk
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
        ← Nat.factorization_le_iff_dvd hd00 hkn]
      intro p
      by_cases hpP : p ∈ P
      · rw [(hkey p hpP).1]
        have := hcon p hpP
        omega
      · rw [hd0out p hpP]
        exact Nat.zero_le _
    obtain ⟨p, hpP, hpa⟩ := hex
    rw [quadraticGauss_eq_prod_primeFactors _ hℓ]
    apply Finset.prod_eq_zero hpP
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hp2 : p ≠ 2 := fun h => by
      subst h
      exact (Nat.not_even_iff_odd.mpr hℓ) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hpP))
    set a := k.natAbs.factorization p
    have h1 : (p : ℤ) ^ a ∣ k := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd _ _
    have h2 : ¬ (p : ℤ) ^ (a + 1) ∣ k := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
      exact Nat.pow_succ_factorization_not_dvd hkn hp
    rw [quadraticGauss_prime_pow_eq p hp hp2 k _ (by omega) a h1 h2, ite_eq_right (by omega),
      ite_eq_right (by omega)]

end AnalyticRankExpDecay

end
