module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Multiplicative

import AnalyticRankExpDecay.ModularForms.RankinSelberg.ThetaUnfolding
import AnalyticRankExpDecay.Shimura.RankinSelberg.Newform
import Mathlib.Tactic.Lemma

/-!
# The theta pieces `Λ_M` as sums over the cusps of `Γ(q)`

For a cusp `r` of `Γ(q)` (`finiteQuotGammaN q ⧸ finiteHInftyGammaN q`, representative
`cuspRepSL2 r`) let `a_r(n)` be the coefficients of `g ∣ σ_r` at width `q` and `c_r = (σ_r⁻¹)₁₀`.
Grouping the cusps by `c₀ = gcd(|c_r|, q)` into the series `𝓛(c₀; s)` (`cuspRS`), the theta piece
at `M ∣ q` is, for `Re s > 1`,

`idx · Λ_M(s) = 2q (M/π)^s (q/4π)^{s+k-1} Γ(s) Γ(s+k-1) ζ(2s) · S_M(s)`,
`S_M(s) = ∑_{c₀ ∣ q} (M/(M,c₀))^{-2s} 𝓛(c₀; s+k-1)`.

The ungrouped identity is `thetaWeakFEPair_Lambda_eq_complex_unfold`. Its ray filter
`rayFilterCoeff M c` is the indicator of the nonzero multiples of `M/(M, c)`, whose Dirichlet series
is `ζ(2s) (M/(M, c))^{-2s}`; since `M ∣ q`, `(M, c) = (M, gcd(|c|, q))` and the sum regroups by
`c₀`.

## Main results

* `thetaL_eq_cuspRS`: the formula above for `Λ_M` in terms of the series `𝓛(c₀; s)`.
-/

@[expose] public noncomputable section

open Complex AnalyticRankExpDecay AnalyticRankExpDecay.Shimura.RankinSelberg
open AnalyticRankExpDecay.ThetaRankinSelberg

namespace AnalyticRankExpDecay.Shimura.ZeroOrder

/-- The index `[Γ₀(q)± : Γ(q)±]` appearing in the unfolding
`thetaWeakFEPair_Lambda_eq_complex_unfold`. -/
def unfoldIdx (g : HolomorphicNewform) : ℕ :=
  ((CongruenceSubgroup.Gamma g.q).withCenter.subgroupOf
    (CongruenceSubgroup.Gamma0 g.q).withCenter).index

/-- `M / (M, a) ∣ b ↔ M ∣ a b`. -/
private lemma div_gcd_dvd_iff {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    M / Nat.gcd M a ∣ b ↔ M ∣ a * b := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left M a) (Nat.gcd_pos_of_pos_left a hM),
    ← Nat.gcd_mul_right, Nat.dvd_gcd_iff]
  exact ⟨fun h => h.2, fun h => ⟨dvd_mul_right M b, h⟩⟩

/-- The ray filter `rayFilterCoeff M c` is the indicator of the nonzero multiples of
`M / (M, c)`. -/
private lemma rayFilterCoeff_eq {M : ℕ} (hM : 0 < M) (c : ℤ) :
    rayFilterCoeff M c =
      fun n : ℕ => if n ≠ 0 ∧ M / Nat.gcd M c.natAbs ∣ n then (1 : ℂ) else 0 := by
  funext n
  simp only [rayFilterCoeff, Int.natCast_dvd]
  congr 2
  apply propext
  rw [div_gcd_dvd_iff hM, div_gcd_dvd_iff hM, mul_comm]

/-- `∑_{d ∣ n, n ≠ 0} n^{-w} = d^{-w} ζ(w)`. -/
private lemma LSeries_multiples {d : ℕ} (hd : 0 < d) {w : ℂ} (hw : 1 < w.re) :
    LSeries (fun n : ℕ => if n ≠ 0 ∧ d ∣ n then (1 : ℂ) else 0) w =
      (d : ℂ) ^ (-w) * riemannZeta w := by
  have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw
  rw [zeta_eq_tsum_one_div_nat_cpow hw, ← tsum_mul_left, LSeries]
  have hinj : Function.Injective (fun m : ℕ => d * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hd h
  rw [← hinj.tsum_eq]
  · congr 1
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, Complex.zero_cpow hw0]
    · have hdm : d * m ≠ 0 := mul_ne_zero hd.ne' hm
      have hdc : (d : ℂ) ^ w ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hw0).mpr (by exact_mod_cast hd.ne')
      have hmc : (m : ℂ) ^ w ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hw0).mpr (by exact_mod_cast hm)
      simp only [LSeries.term, hdm, ↓reduceIte, ne_eq, not_false_eq_true, dvd_mul_right,
        and_self, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
      field_simp
  · intro n hn
    by_contra hnr
    apply hn
    simp only [LSeries.term]
    split_ifs with h0 h1
    · rfl
    · exact absurd (by obtain ⟨m, rfl⟩ := h1.2; exact ⟨m, rfl⟩) hnr
    · simp

/-- **`Λ_M` through the cusp series**: for `M ∣ q` and `Re s > 1`, `idx · Λ_M(s)` is an explicit
factor times `∑_{c₀ ∣ q} (M/(M,c₀))^{-2s} 𝓛(c₀; s + k - 1)`. -/
theorem thetaL_eq_cuspRS (g : HolomorphicNewform) {M : ℕ} (hM0 : 0 < M) (hM : M ∣ level g)
    {s : ℂ} (hs : 1 < s.re) :
    (unfoldIdx g : ℂ) * thetaL g M s =
      2 * (g.q : ℂ) * ((M : ℂ) / (Real.pi : ℂ)) ^ s *
        ((g.q : ℂ) / (4 * Real.pi : ℂ)) ^ (s + (g.k : ℂ) - 1) *
        Complex.Gamma s * Complex.Gamma (s + (g.k : ℂ) - 1) * riemannZeta (2 * s) *
        ∑ c₀ ∈ g.q.divisors,
          (((M / Nat.gcd M c₀ : ℕ) : ℂ)) ^ (-(2 * s)) * cuspRS g c₀ (s + (g.k : ℂ) - 1) := by
  classical
  have hk : 1 ≤ g.k := le_trans (by norm_num) g.two_le_k
  have hq : 0 < g.q := NeZero.pos g.q
  have hMq : M ∣ g.q := hM
  let inst : Fintype (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :=
    @Fintype.ofFinite _ (@Finite.of_surjective _ _ (finite_finiteQuotGammaN g.q) _
      (QuotientGroup.mk_surjective))
  have h := thetaWeakFEPair_Lambda_eq_complex_unfold (N := g.q) hk (rsForm g) (rsForm_mem g)
    hM0 hMq hs
  simp only at h
  simp only [thetaL, hM0, ↓reduceDIte]
  rw [unfoldIdx, h]
  have hsum :
      (∑ r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q,
          LSeries (rayFilterCoeff M ((cuspRepSL2 r)⁻¹ 1 0)) (2 * s) *
          LSeries (fun n : ℕ ↦
            ((‖(UpperHalfPlane.qExpansion (g.q : ℝ)
              (gammaSlashCusp (rsForm g) (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ))
            (s + (g.k : ℂ) - 1)) =
        riemannZeta (2 * s) *
          ∑ c₀ ∈ g.q.divisors,
            (((M / Nat.gcd M c₀ : ℕ) : ℂ)) ^ (-(2 * s)) * cuspRS g c₀ (s + (g.k : ℂ) - 1) := by
    have h2s : 1 < (2 * s).re := by simp; linarith
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := g.q.divisors)
      (g := fun r => Nat.gcd ((cuspRepSL2 r)⁻¹ 1 0).natAbs g.q)
      (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    simp only [cuspRS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    have hg : Nat.gcd M ((cuspRepSL2 r)⁻¹ 1 0).natAbs = Nat.gcd M c₀ := by
      rw [← hr.2, ← Nat.gcd_assoc, Nat.gcd_eq_left
        ((Nat.gcd_dvd_left _ _).trans hMq)]
    rw [rayFilterCoeff_eq hM0, LSeries_multiples
      (Nat.div_pos (Nat.le_of_dvd hM0 (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hM0))
      h2s, hg]
    ring
  rw [hsum]
  ring

end AnalyticRankExpDecay.Shimura.ZeroOrder
