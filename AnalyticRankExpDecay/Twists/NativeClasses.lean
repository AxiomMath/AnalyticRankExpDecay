module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.Twists.Associativity
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Reduction to finitely many native classes

The tail count `F_g(D, R)` is bounded by a finite sum, over the fixed discriminant factors
`δ ∈ 𝒜_g` and the admissible odd classes `(s, a)` modulo `Q_{g_δ}`, of the number of `e` in the
class `𝒞_{g_δ,s,a}` of native size `X_δ(D) ≤ |e| ≤ 2 X_δ(D)` whose analytic rank `r_{g_δ,e}` is at
least `R`.

The proof splits each counted `Δ = δ e` (`fundamental_bad_decomposition`), places `e` in a class
`(s, a)` with `a` reduced into `[0, Q_{g_δ})` (`iUnion_localClass_eq`, via the seed support
`prime_dvd_level_primitiveSeed`), transfers the rank `r_{g,δe} = r_{g_δ,e}` by the associativity
of primitive twists, and bounds the count by the cardinality of the union of the images `δ · 𝒞`.

## Main results

* `rankCountGE_le_sum_nativeClasses`: the reduction of `F_g(D, R)` to the native classes.
-/

@[expose] public section

open scoped BigOperators

namespace AnalyticRankExpDecay

/-- If `Δ = δ·e` with `δ ≠ 0` and `D ≤ |Δ| ≤ 2D`, then the native scale bound
`X_δ(D) = D/|δ| ≤ |e| ≤ 2D/|δ| = 2 X_δ(D)` holds. -/
private lemma nativeScale_bounds {δ e : ℤ} (hδ : δ ≠ 0) {D : ℝ}
    (hDb : D ≤ |(δ * e : ℝ)|) (hDle : |(δ * e : ℝ)| ≤ 2 * D) :
    nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ := by
  have hδabs : 0 < |(δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hδ)
  have h1 : D ≤ |(e : ℝ)| * |(δ : ℝ)| := by
    rw [abs_mul (δ : ℝ) (e : ℝ), mul_comm] at hDb
    exact hDb
  have h2 : |(e : ℝ)| * |(δ : ℝ)| ≤ 2 * D := by
    rw [abs_mul (δ : ℝ) (e : ℝ), mul_comm] at hDle
    exact hDle
  unfold nativeScale
  constructor
  · exact (div_le_iff₀ hδabs).mpr h1
  · have hle : |(e : ℝ)| ≤ (2 * D) / |(δ : ℝ)| := (le_div_iff₀ hδabs).mpr h2
    rw [show 2 * (D / |(δ : ℝ)|) = (2 * D) / |(δ : ℝ)| by ring]
    exact hle

/-- An integer `e` with `|e| ≤ 2X` and `X ≥ 0` lies in `Icc (-⌊2X⌋) ⌊2X⌋`. -/
private lemma mem_Icc_abs_le {e : ℤ} {X : ℝ} (h : |(e : ℝ)| ≤ 2 * X) :
    e ∈ Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋ := by
  rw [Finset.mem_Icc]
  constructor
  · have habs : -(2 * X) ≤ (e : ℝ) := (abs_le.mp h).1
    have hq : -(e : ℝ) ≤ 2 * X := by linarith
    have hfloor : (-e : ℤ) ≤ ⌊2 * X⌋ := (Int.le_floor).mpr (by simpa using hq)
    exact (neg_le.mp hfloor)
  · have habs : (e : ℝ) ≤ 2 * X := (abs_le.mp h).2
    exact (Int.le_floor).mpr (by simpa using habs)

/-- Analytic rank of the seed twist equals the original twist: `r_{g_δ,e} = r_{g,δ·e}`. -/
private lemma analyticRank_primitiveSeed_eq (g : HolomorphicNewform)
    {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g) (he : IsFundamental e) (hD : IsFundamental (δ * e)) :
    analyticRank g (δ * e) = analyticRank (primitiveSeed g δ) e := by
  unfold analyticRank twistL
  congr 1
  funext s
  rw [primitiveTwist_primitiveSeed_eq_primitiveTwist g hδ he hD]

/-- An odd `e` coprime to `2 q_g` is coprime to `2 q_{g_δ}` for `δ ∈ 𝒜_g`. -/
lemma coprime_two_mul_level_primitiveSeed (g : HolomorphicNewform) {δ e : ℤ}
    (hδ : δ ∈ fixedDiscriminants g) (hcop : Nat.Coprime e.natAbs (2 * level g)) :
    Nat.Coprime e.natAbs (2 * level (primitiveSeed g δ)) := by
  apply Nat.coprime_of_dvd
  intro k hk hke hk2
  have hkg : k ∣ 2 * level g := by
    rcases (Nat.Prime.dvd_mul hk).mp hk2 with h | h
    · exact h.trans (dvd_mul_right 2 _)
    · exact prime_dvd_level_primitiveSeed g hδ hk h
  have hk1 : k ∣ Nat.gcd e.natAbs (2 * level g) := Nat.dvd_gcd hke hkg
  rw [hcop] at hk1
  exact hk.ne_one (Nat.dvd_one.mp hk1)

open scoped Classical in
/-- Every counted `Δ` lies in the image `δ · e` of some native class count. -/
private lemma mem_native_cover (g : HolomorphicNewform) (D R : ℝ)
    (hD : 3 ≤ D) {Δ : ℤ}
    (hΔ : Δ ∈ (twistFamily D).filter (fun Δ => R ≤ (analyticRank g Δ : ℝ))) :
    ∃ δ ∈ fixedDiscriminants g, ∃ s ∈ ({-1, 1} : Finset ℤ),
      ∃ a ∈ (Finset.range (classModulus (primitiveSeed g δ))).filter
          (fun a => Nat.Coprime a (classModulus (primitiveSeed g δ)) ∧ s * (a : ℤ) ≡ 1 [ZMOD 4]),
        ∃ e ∈ (Finset.Icc (-⌊2 * nativeScale D δ⌋) ⌊2 * nativeScale D δ⌋).filter
              (fun e : ℤ => e ∈ localClass (primitiveSeed g δ) s (a : ℤ) ∧
                nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ ∧
                R ≤ (analyticRank (primitiveSeed g δ) e : ℝ)), δ * e = Δ := by
  rw [Finset.mem_filter] at hΔ
  obtain ⟨hfam, hrank⟩ := hΔ
  unfold twistFamily at hfam
  rw [Finset.mem_filter] at hfam
  obtain ⟨-, hfund, hlo, hhi⟩ := hfam
  obtain ⟨⟨δ, e⟩, ⟨hδ, he, hodd, hcop, hΔe⟩, -⟩ := fundamental_bad_decomposition g hfund
  simp only at hδ he hodd hcop hΔe
  subst hΔe
  have hδ0 : δ ≠ 0 := by
    intro h
    exact hfund.ne_zero (by rw [h, zero_mul])
  set h := primitiveSeed g δ with hh
  have hQpos : 0 < classModulus h := by
    unfold classModulus
    exact Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  set Q := classModulus h with hQ
  have hcop' : Nat.Coprime e.natAbs (2 * level h) := coprime_two_mul_level_primitiveSeed g hδ hcop
  have hmem : e ∈ {e : ℤ | IsFundamental e ∧ Odd e ∧ Nat.Coprime e.natAbs (2 * level h)} :=
    ⟨he, hodd, hcop'⟩
  rw [← iUnion_localClass_eq h] at hmem
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨s, hs, hmem⟩ := hmem
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨a, ⟨hacop, hsa⟩, hea⟩ := hmem
  have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hnn : 0 ≤ a % (Q : ℤ) := Int.emod_nonneg a hQz
  set a' : ℕ := (a % (Q : ℤ)).toNat with ha'
  have ha'z : (a' : ℤ) = a % (Q : ℤ) := Int.toNat_of_nonneg hnn
  have hmodQ : (a' : ℤ) ≡ a [ZMOD (Q : ℤ)] := by
    rw [ha'z]; exact Int.mod_modEq a Q
  refine ⟨δ, hδ, s, by simpa using hs, a', ?_, e, ?_, rfl⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · have : (a' : ℤ) < Q := by
        rw [ha'z]; exact Int.emod_lt_of_pos a (by exact_mod_cast hQpos)
      exact_mod_cast this
    · have hc : IsCoprime (a' : ℤ) (Q : ℤ) := isCoprime_of_modEq hacop hmodQ
      have := isCoprime_int_iff_natAbs.mp hc
      simpa using this
    · have h4 : (4 : ℤ) ∣ (Q : ℤ) := by exact_mod_cast four_dvd_classModulus h
      exact ((hmodQ.of_dvd h4).mul_left s).trans hsa
  · have hX : 0 ≤ nativeScale D δ := by
      unfold nativeScale
      exact div_nonneg (by linarith) (abs_nonneg _)
    have hlo' : D ≤ |((δ : ℝ) * (e : ℝ))| := by exact_mod_cast hlo
    have hhi' : |((δ : ℝ) * (e : ℝ))| ≤ 2 * D := by exact_mod_cast hhi
    obtain ⟨hb1, hb2⟩ := nativeScale_bounds hδ0 hlo' hhi'
    rw [Finset.mem_filter]
    refine ⟨mem_Icc_abs_le hb2, ?_, hb1, hb2, ?_⟩
    · obtain ⟨r, hr, hsq, hrQ, her⟩ := hea
      exact ⟨r, hr, hsq, hrQ.trans hmodQ.symm, her⟩
    · rw [← analyticRank_primitiveSeed_eq g hδ he hfund]
      exact hrank

open scoped Classical in
/-- **Reduction to finitely many native classes.** For `D ≥ 3` and every `R`,
`F_g(D,R) ≤ ∑_{δ ∈ 𝒜_g} ∑_{s = ±1, a mod Q_{g_δ}, (a, Q_{g_δ}) = 1, s a ≡ 1 (4)}
  #{e ∈ 𝒞_{g_δ,s,a} : X_δ(D) ≤ |e| ≤ 2 X_δ(D), r_{g_δ,e} ≥ R}`,
where `g_δ = (g ⊗ χ_δ)^new` is the primitive seed and `X_δ(D) = D / |δ|` the native scale.
The residues `a mod Q_{g_δ}` are represented by `a ∈ {0, …, Q_{g_δ} - 1}`; the class `𝒞_{g_δ,s,a}`
is `localClass`, and the integers `e` counted lie in `[-⌊2X⌋, ⌊2X⌋]` (equivalently
`|e| ≤ 2X`), so each count is the cardinality of an explicit finite set. -/
theorem rankCountGE_le_sum_nativeClasses (g : HolomorphicNewform) (D R : ℝ)
    (hD : 3 ≤ D) :
    rankCountGE g D R ≤
      ∑ δ ∈ fixedDiscriminants g,
        ∑ s ∈ ({-1, 1} : Finset ℤ),
          ∑ a ∈ (Finset.range (classModulus (primitiveSeed g δ))).filter
              (fun a => Nat.Coprime a (classModulus (primitiveSeed g δ)) ∧
                s * (a : ℤ) ≡ 1 [ZMOD 4]),
            ((Finset.Icc (-⌊2 * nativeScale D δ⌋) ⌊2 * nativeScale D δ⌋).filter
              (fun e : ℤ => e ∈ localClass (primitiveSeed g δ) s (a : ℤ) ∧
                nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ ∧
                R ≤ (analyticRank (primitiveSeed g δ) e : ℝ))).card := by
  unfold rankCountGE
  calc _ ≤ ((fixedDiscriminants g).biUnion fun δ => ({-1, 1} : Finset ℤ).biUnion fun s =>
          ((Finset.range (classModulus (primitiveSeed g δ))).filter
              (fun a => Nat.Coprime a (classModulus (primitiveSeed g δ)) ∧
                s * (a : ℤ) ≡ 1 [ZMOD 4])).biUnion fun a =>
            ((Finset.Icc (-⌊2 * nativeScale D δ⌋) ⌊2 * nativeScale D δ⌋).filter
              (fun e : ℤ => e ∈ localClass (primitiveSeed g δ) s (a : ℤ) ∧
                nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ ∧
                R ≤ (analyticRank (primitiveSeed g δ) e : ℝ))).image (fun e => δ * e)).card := by
        apply Finset.card_le_card
        intro Δ hΔ
        obtain ⟨δ, hδ, s, hs, a, ha, e, he, rfl⟩ := mem_native_cover g D R hD hΔ
        exact Finset.mem_biUnion.mpr ⟨δ, hδ, Finset.mem_biUnion.mpr ⟨s, hs,
          Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩⟩⟩
    _ ≤ _ := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun δ _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
        exact Finset.card_image_le


end AnalyticRankExpDecay

end
