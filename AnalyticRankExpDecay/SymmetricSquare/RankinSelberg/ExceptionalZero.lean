module

public import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.PartialFractions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exceptional-zero region for `ζ(s) L(s, sym² g)`

For a parameter system `Φ` with `IsFormParameterSystem Φ` and `SymSquareBase Φ`, and with
Deligne's bound `RamanujanPetersson.norm_satake_le_one`, the function
`F(s) = ζ(s) L(s, sym² g)` (that is, `L(s, g × g)`) has at most one zero in
`σ ≥ 1 - b / log(3 + |t|)`, and such a zero is real and `< 1` (Humphries–Thorner, Theorem 2.1(1),
for `n = 2` over `ℚ`).

The proof follows Humphries–Thorner, §5.1 (proof of their Theorem 5.1), with the Hadamard product
replaced by the local partial fractions of `RankinSelberg.local_partial_fractions`; put
`σ = 1 + δ`.

* `Re[3 F'/F(σ) + 4 F'/F(σ+iγ) + F'/F(σ+2iγ)] ≤ 8 K` (positivity,
  `re_weighted_logDeriv_le`), and the local partial fractions together with the pole of `F` at
  `1` give `4/(σ - β) ≤ 3/δ + 4δ/(δ²+γ²) + δ/(δ²+4γ²) + M log(3+|γ|)`; for `|γ| ≥ 2δ`,
  `δ = 1/(40 M log(3+|γ|))`, this forces `β ≤ 1 - c/log(3+|γ|)` (`caseA`);
* for `0 < |γ| < 2δ`, the conjugate zero `ρ̄` (self-duality, `F(s̄) = conj F(s)`) and the real
  point give `2(σ-β)/((σ-β)² + γ²) ≤ 1/δ + M`, impossible near `1` (`caseB`);
* two real zeros near `1` give `2/(σ - β) ≤ 1/δ + M`, impossible (`caseC`); and `F(1) ≠ 0`.

## Main results

* `RankinSelberg.rankin_zero_region`: the zeros of `F` in `σ ≥ 1 - b/log(3+|t|)` are real,
  `< 1`, and there is at most one.
* `RankinSelberg.exists_eq_zero_unique_of_symSquareBase`: the same statement, written for
  the product `ζ(s) L(s, sym² Φ g)`.

## References

* P. Humphries, J. Thorner, *Towards a GL_n variant of the Hoheisel phenomenon*, Trans. Amer. Math.
  Soc. 375 (2022), 1801–1824, arXiv:2004.09488, Theorem 2.1 and §5.1 (Theorem 5.1 and its proof).
-/

@[expose] public section

open Complex Filter Topology Set

namespace AnalyticRankExpDecay.RankinSelberg

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

theorem one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem one_le_logT (T : ℝ) : 1 ≤ Real.log (3 + |T|) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg T]))

theorem log_three_le_logT (T : ℝ) : Real.log 3 ≤ Real.log (3 + |T|) :=
  Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])

theorem logT_two_mul_le (T : ℝ) : Real.log (3 + |2 * T|) ≤ 2 * Real.log (3 + |T|) := by
  have h := Real.log_pow (3 + |T|) 2
  push_cast at h
  rw [← h]
  refine Real.log_le_log (by positivity) ?_
  rw [abs_mul, abs_two]
  nlinarith [abs_nonneg T]

theorem re_nat_div_sub (m : ℕ) (z ρ : ℂ) :
    ((m : ℂ) / (z - ρ)).re = m * (z.re - ρ.re) / ((z.re - ρ.re) ^ 2 + (z.im - ρ.im) ^ 2) := by
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [natCast_re, natCast_im, sub_re, sub_im, zero_mul]
  ring

/-- The zeros of `F` lie in `Re s ≤ 1`, avoid `1`, and are zeros of `H`. -/
theorem rankinOf_zero_facts (hB : SymSquareBase Φ) (g : HolomorphicNewform) {ρ : ℂ}
    (hρ : rankinOf Φ g ρ = 0) : ρ.re ≤ 1 ∧ ρ ≠ 1 ∧ poleRemovedExt Φ g ρ = 0 := by
  have h1 : ρ ≠ 1 := by
    rintro rfl; exact rankinOf_one_ne_zero hB g hρ
  refine ⟨?_, h1, (poleRemovedExt_eq_zero_iff g h1).mpr hρ⟩
  by_contra h
  exact rankinOf_ne_zero hB g (not_le.mp h) hρ

/-- The zeros of `H` are zeros of `F`. -/
theorem poleRemovedExt_zero_facts (hB : SymSquareBase Φ) (g : HolomorphicNewform) {ρ : ℂ}
    (hρ : poleRemovedExt Φ g ρ = 0) : ρ ≠ 1 ∧ rankinOf Φ g ρ = 0 := by
  have h1 : ρ ≠ 1 := by
    rintro rfl; exact (poleRemovedExt_one hB g).1 hρ
  exact ⟨h1, (poleRemovedExt_eq_zero_iff g h1).mp hρ⟩

/-- The positivity statements used: `Re F'/F(σ) ≤ K` and the `3, 4, 1` combination. -/
theorem positivity_three_four_one (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (g : HolomorphicNewform) {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    3 * (logDeriv (rankinOf Φ g) σ).re +
        4 * (logDeriv (rankinOf Φ g) ((σ : ℂ) + (γ : ℂ) * I)).re +
        (logDeriv (rankinOf Φ g) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re ≤ 8 * badConst g := by
  have hw : TrigNonneg ![(3 : ℝ), 4, 1] ![0, γ, 2 * γ] := by
    intro θ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, Real.cos_zero]
    have h2 : Real.cos (2 * γ * θ) = 2 * Real.cos (γ * θ) ^ 2 - 1 := by
      rw [mul_assoc, Real.cos_two_mul]
    rw [h2]
    nlinarith [sq_nonneg (1 + Real.cos (γ * θ))]
  have h := re_weighted_logDeriv_le hΦ hB hRP g _ _ hw hσ
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.add_re] at h
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  norm_num at h
  push_cast
  linarith

theorem positivity_one (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (g : HolomorphicNewform) {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv (rankinOf Φ g) σ).re ≤ badConst g := by
  have hw : TrigNonneg ![(1 : ℝ)] ![0] := by
    intro θ; simp
  have h := re_weighted_logDeriv_le hΦ hB hRP g _ _ hw hσ
  simpa using h

/-! ### The local data -/

/-- The partial-fraction sum `∑_{ρ ∈ U} m_ρ/(z - ρ)` over zeros of `H`. -/
noncomputable def zsum (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (U : Finset ℂ) (z : ℂ) : ℂ :=
  ∑ ρ ∈ U, (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ)

/-- The conclusion of `local_partial_fractions` for a constant `Kl` and windows `W T`: `W T` is
the set of zeros of `H` within `3/4` of `3/2 + iT`, and `H'/H` is the sum over them up to
`Kl log(3 + |T|)`. -/
structure LocalPF (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (Kl : ℝ) (W : ℝ → Finset ℂ) : Prop where
  mem : ∀ T : ℝ, ∀ ρ ∈ W T, poleRemovedExt Φ g ρ = 0 ∧ ‖ρ - stripCenter T‖ ≤ 3 / 4
  all : ∀ (T : ℝ) (ρ : ℂ), poleRemovedExt Φ g ρ = 0 → ‖ρ - stripCenter T‖ ≤ 3 / 4 → ρ ∈ W T
  bound : ∀ (T : ℝ) (z : ℂ), ‖z - stripCenter T‖ ≤ 2 / 3 → poleRemovedExt Φ g z ≠ 0 →
    ‖logDeriv (poleRemovedExt Φ g) z - zsum Φ g (W T) z‖ ≤ Kl * Real.log (3 + |T|)

theorem exists_localPF (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    ∃ Kl : ℝ, 0 < Kl ∧ ∃ W : ℝ → Finset ℂ, LocalPF Φ g Kl W := by
  obtain ⟨Kl, hKl, hloc⟩ := local_partial_fractions hB g
  choose W hW1 hW2 hW3 using hloc
  exact ⟨Kl, hKl, W, ⟨hW1, hW2, hW3⟩⟩

section LocalData

variable {g : HolomorphicNewform} {Kl : ℝ} {W : ℝ → Finset ℂ}

theorem LocalPF.zero_re (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ W T) : ρ.re ≤ 1 :=
  (rankinOf_zero_facts hB g (poleRemovedExt_zero_facts hB g (hP.mem T ρ hρ).1).2).1

theorem LocalPF.term_nonneg (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {z : ℂ}
    (hz : 1 < z.re) {ρ : ℂ} (hρ : ρ ∈ W T) :
    0 ≤ ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ)).re := by
  have hρre := hP.zero_re hB hρ
  rw [re_nat_div_sub]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)

theorem LocalPF.sum_le (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {z : ℂ}
    (hz : 1 < z.re) {U : Finset ℂ} (hU : U ⊆ W T) :
    ∑ ρ ∈ U, ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ)).re ≤
        (zsum Φ g (W T) z).re := by
  rw [zsum, Complex.re_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hU fun ρ hρ _ => hP.term_nonneg hB hz hρ

theorem LocalPF.zsum_nonneg (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {z : ℂ}
    (hz : 1 < z.re) : 0 ≤ (zsum Φ g (W T) z).re := by
  simpa using hP.sum_le hB hz (Finset.empty_subset (W T))

/-- The term of a zero `ρ` at a real point `σ`. -/
theorem LocalPF.le_re_term_real (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ W T) {σ : ℝ} (hσ : 1 < σ) :
    (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) ≤
      ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / ((σ : ℂ) - ρ)).re := by
  have hρre := hP.zero_re hB hρ
  have hm := one_le_analyticOrderNat hB g (hP.mem T ρ hρ).1
  rw [re_nat_div_sub]
  simp only [ofReal_re, ofReal_im, zero_sub, neg_sq]
  have hden : 0 < (σ - ρ.re) ^ 2 + ρ.im ^ 2 := by
    have : 0 < σ - ρ.re := by linarith
    positivity
  rw [div_le_div_iff_of_pos_right hden]
  have : (1 : ℝ) ≤ analyticOrderNatAt (poleRemovedExt Φ g) ρ := by exact_mod_cast hm
  have : 0 ≤ σ - ρ.re := by linarith
  nlinarith

/-- The term of a zero `ρ` at the point `σ + i Im ρ`. -/
theorem LocalPF.le_re_term_level (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ W T) {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - ρ.re) ≤
      ((analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (((σ : ℂ) + (ρ.im : ℂ) * I) - ρ)).re := by
  have hρre := hP.zero_re hB hρ
  have hm := one_le_analyticOrderNat hB g (hP.mem T ρ hρ).1
  rw [re_nat_div_sub]
  have e1 : ((σ : ℂ) + (ρ.im : ℂ) * I).re = σ := by simp
  have e2 : ((σ : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  rw [e1, e2, sub_self, zero_pow two_ne_zero, add_zero]
  have hpos : 0 < σ - ρ.re := by linarith
  have : (1 : ℝ) ≤ analyticOrderNatAt (poleRemovedExt Φ g) ρ := by exact_mod_cast hm
  rw [show (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℝ) * (σ - ρ.re) / (σ - ρ.re) ^ 2 =
    (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℝ) / (σ - ρ.re) by field_simp]
  exact div_le_div_of_nonneg_right this hpos.le

/-- The local lower bound for `Re F'/F(σ + iT)`. -/
theorem LocalPF.le_re_logDeriv (hB : SymSquareBase Φ) (hP : LocalPF Φ g Kl W) (T : ℝ)
    {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 7 / 6) :
    (zsum Φ g (W T) ((σ : ℂ) + (T : ℂ) * I)).re - (σ - 1) / ((σ - 1) ^ 2 + T ^ 2) -
        Kl * Real.log (3 + |T|) ≤
      (logDeriv (rankinOf Φ g) ((σ : ℂ) + (T : ℂ) * I)).re := by
  set z := (σ : ℂ) + (T : ℂ) * I with hz
  have hzre : z.re = σ := by simp [hz]
  have hzim : z.im = T := by simp [hz]
  have hz1 : z ≠ 1 := by intro h; rw [h] at hzre; simp at hzre; linarith
  have hFz : rankinOf Φ g z ≠ 0 := rankinOf_ne_zero hB g (by rw [hzre]; exact hσ)
  have hHz : poleRemovedExt Φ g z ≠ 0 := fun h => hFz ((poleRemovedExt_eq_zero_iff g hz1).mp h)
  have hzc : ‖z - stripCenter T‖ ≤ 2 / 3 := by
    have e : z - stripCenter T = ((σ - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hz, stripCenter]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h3 := hP.bound T z hzc hHz
  have hLD := logDeriv_poleRemovedExt hB g hz1 hFz
  have hre1 : (1 / (z - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + T ^ 2) := by
    have := re_nat_div_sub 1 z 1
    simp only [Nat.cast_one, one_re, one_im, sub_zero, one_mul, hzre, hzim] at this
    exact this
  have hre : (zsum Φ g (W T) z - logDeriv (poleRemovedExt Φ g) z).re ≤ Kl * Real.log (3 + |T|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]; exact h3
  rw [hLD, Complex.sub_re, Complex.add_re, hre1] at hre
  linarith

/-- The local upper bound for `Re ∑` at a real point. -/
theorem LocalPF.re_zsum_real_le (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (hP : LocalPF Φ g Kl W) {σ : ℝ} (hσ : 1 < σ)
    (hσ' : σ ≤ 7 / 6) :
    (zsum Φ g (W 0) (σ : ℂ)).re ≤ 1 / (σ - 1) + badConst g + Kl * Real.log 3 := by
  have hz1 : (σ : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hFz : rankinOf Φ g σ ≠ 0 := rankinOf_ne_zero hB g (by simpa using hσ)
  have hHz : poleRemovedExt Φ g σ ≠ 0 := fun h => hFz ((poleRemovedExt_eq_zero_iff g hz1).mp h)
  have hzc : ‖(σ : ℂ) - stripCenter 0‖ ≤ 2 / 3 := by
    have e : (σ : ℂ) - stripCenter 0 = ((σ - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [stripCenter]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h3 := hP.bound 0 σ hzc hHz
  have hre : (zsum Φ g (W 0) σ - logDeriv (poleRemovedExt Φ g) σ).re ≤ Kl * Real.log
      (3 + |(0 : ℝ)|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]; exact h3
  rw [Complex.sub_re, logDeriv_poleRemovedExt hB g hz1 hFz, Complex.add_re] at hre
  have hP1 := positivity_one hΦ hB hRP g hσ
  have h1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h1] at hre
  simp only [abs_zero, add_zero] at hre
  linarith

end LocalData

/-! ### The three cases -/

section Cases

variable {g : HolomorphicNewform} {Kl : ℝ} {W : ℝ → Finset ℂ}

/-- The constant `M = 8 K_bad + 9 K_l + 1`. -/
noncomputable def bigM (g : HolomorphicNewform) (Kl : ℝ) : ℝ := 8 * badConst g + 9 * Kl + 1

theorem one_le_bigM (hKl : 0 < Kl) : 1 ≤ bigM g Kl := by
  have := badConst_nonneg g; rw [bigM]; linarith

/-- **Case A** (`|γ| ≥ 1/(20 M log(3+|γ|))`): `β < 1 - 1/(2000 M log(3+|γ|))`. -/
theorem caseA (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (hKl : 0 < Kl) (hP : LocalPF Φ g Kl W) {ρ : ℂ}
    (hρ : rankinOf Φ g ρ = 0)
    (hbig : 1 / (20 * bigM g Kl * Real.log (3 + |ρ.im|)) ≤ |ρ.im|) :
    ρ.re < 1 - 1 / (2000 * bigM g Kl * Real.log (3 + |ρ.im|)) := by
  set M := bigM g Kl with hM
  have hM1 : 1 ≤ M := one_le_bigM hKl
  set γ := ρ.im with hγ
  set β := ρ.re with hβ
  have hL1 : 1 ≤ Real.log (3 + |γ|) := one_le_logT γ
  have hKb := badConst_nonneg g
  obtain ⟨hβ1, -, -⟩ := rankinOf_zero_facts hB g hρ
  set δ : ℝ := 1 / (40 * M * Real.log (3 + |γ|)) with hδ
  have hδpos : 0 < δ := by positivity
  have hML1 : 1 ≤ M * Real.log (3 + |γ|) := by nlinarith
  have hδle : δ ≤ 1 / 40 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2δ : 2 * δ ≤ |γ| := by
    have : 2 * δ = 1 / (20 * M * Real.log (3 + |γ|)) := by rw [hδ]; field_simp; ring
    rw [this]; exact hbig
  by_contra hcon
  push Not at hcon
  have hβδ : 1 - β ≤ δ / 50 := by
    have : 1 / (2000 * M * Real.log (3 + |γ|)) = δ / 50 := by rw [hδ]; field_simp; ring
    linarith
  have hβ34 : 3 / 4 ≤ β := by linarith
  set σ := 1 + δ with hσ
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 7 / 6 := by linarith
  have hP3 := positivity_three_four_one hΦ hB hRP g hσ1 γ
  have hD0 := hP.le_re_logDeriv hB 0 hσ1 hσ2
  have hDγ := hP.le_re_logDeriv hB γ hσ1 hσ2
  have hD2 := hP.le_re_logDeriv hB (2 * γ) hσ1 hσ2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero] at hD0
  have hS0 : 0 ≤ (zsum Φ g (W 0) (σ : ℂ)).re := hP.zsum_nonneg hB (by simpa using hσ1)
  have hS2 : 0 ≤ (zsum Φ g (W (2 * γ)) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re :=
    hP.zsum_nonneg hB (by simpa using hσ1)
  have hρW : ρ ∈ W γ := by
    refine hP.all γ ρ (rankinOf_zero_facts hB g hρ).2.2 ?_
    have e : ρ - stripCenter γ = ((β - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [stripCenter, hβ, hγ]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hSγ : 1 / (σ - β) ≤ (zsum Φ g (W γ) ((σ : ℂ) + (γ : ℂ) * I)).re := by
    have h1 := hP.le_re_term_level hB hρW hσ1
    have h2 := hP.sum_le hB (T := γ) (z := (σ : ℂ) + (γ : ℂ) * I) (by simpa using hσ1)
      (Finset.singleton_subset_iff.mpr hρW)
    rw [Finset.sum_singleton] at h2
    exact h1.trans h2
  have hL0 : Real.log 3 ≤ Real.log (3 + |γ|) := log_three_le_logT γ
  have hL2 : Real.log (3 + |2 * γ|) ≤ 2 * Real.log (3 + |γ|) := logT_two_mul_le γ
  have hγ2 : (2 * δ) ^ 2 ≤ γ ^ 2 := by
    rw [← sq_abs γ]; exact pow_le_pow_left₀ (by positivity) h2δ 2
  have hden1 : (σ - 1) / ((σ - 1) ^ 2 + γ ^ 2) ≤ 1 / (5 * δ) := by
    rw [show σ - 1 = δ by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hden2 : (σ - 1) / ((σ - 1) ^ 2 + (2 * γ) ^ 2) ≤ 1 / (17 * δ) := by
    rw [show σ - 1 = δ by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hden0 : (σ - 1) / ((σ - 1) ^ 2 + (0 : ℝ) ^ 2) = 1 / δ := by
    rw [show σ - 1 = δ by ring, zero_pow two_ne_zero, add_zero]; field_simp
  rw [hden0] at hD0
  have hML : M * Real.log (3 + |γ|) = 1 / (40 * δ) := by rw [hδ]; field_simp
  have hk1 : Kl * Real.log 3 ≤ Kl * Real.log (3 + |γ|) := mul_le_mul_of_nonneg_left hL0 hKl.le
  have hk2 : Kl * Real.log (3 + |2 * γ|) ≤ Kl * (2 * Real.log (3 + |γ|)) :=
    mul_le_mul_of_nonneg_left hL2 hKl.le
  have hk3 : badConst g ≤ badConst g * Real.log (3 + |γ|) := le_mul_of_one_le_right hKb hL1
  have hk5 : M * Real.log (3 + |γ|) = 8 * (badConst g * Real.log (3 + |γ|)) +
      9 * (Kl * Real.log (3 + |γ|)) + Real.log (3 + |γ|) := by
    rw [hM, bigM]; ring
  have hk2' : Kl * (2 * Real.log (3 + |γ|)) = 2 * (Kl * Real.log (3 + |γ|)) := by ring
  have hcomb : 4 * (1 / (σ - β)) ≤
      3 * (1 / δ) + 4 * (1 / (5 * δ)) + 1 / (17 * δ) + 1 / (40 * δ) := by
    linarith
  have hσβ : 0 < σ - β := by linarith
  have key : 4 * (1 / (σ - β)) ≤ (3 + 4 / 5 + 1 / 17 + 1 / 40) / δ := by
    have : 3 * (1 / δ) + 4 * (1 / (5 * δ)) + 1 / (17 * δ) + 1 / (40 * δ) =
        (3 + 4 / 5 + 1 / 17 + 1 / 40) / δ := by field_simp
    linarith
  rw [mul_one_div, div_le_div_iff₀ hσβ hδpos] at key
  linarith

theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

/-- The window at height `0` contains the zeros near `1`. -/
theorem mem_W0 (hP : LocalPF Φ g Kl W) {ρ : ℂ} (hρ : poleRemovedExt Φ g ρ = 0)
    (hre : 9 / 10 ≤ ρ.re) (hre' : ρ.re ≤ 1) (him : |ρ.im| ≤ 1 / 10) : ρ ∈ W 0 := by
  refine hP.all 0 ρ hρ ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ρ - stripCenter 0).re = ρ.re - 3 / 2 := by simp [stripCenter]
  have e2 : (ρ - stripCenter 0).im = ρ.im := by simp [stripCenter]
  rw [e1, e2, abs_of_nonpos (by linarith)]
  linarith

/-- The upper bound `Re ∑ ≤ (33/32)/δ` at `σ = 1 + δ`, `δ = 1/(8M)`. -/
theorem re_zsum_le (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (hKl : 0 < Kl) (hP : LocalPF Φ g Kl W) :
    (zsum Φ g (W 0) ((1 + 1 / (8 * bigM g Kl) : ℝ) : ℂ)).re ≤
      (33 / 32) / (1 / (8 * bigM g Kl)) := by
  set M := bigM g Kl with hM
  have hM1 : 1 ≤ M := one_le_bigM hKl
  set δ : ℝ := 1 / (8 * M) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 8 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h := hP.re_zsum_real_le hΦ hB hRP (σ := 1 + δ) (by linarith) (by linarith)
  have hKb := badConst_nonneg g
  have hl3 : Kl * Real.log 3 ≤ 2 * Kl := by nlinarith [log_three_le_two]
  have hMδ : M = 1 / (8 * δ) := by rw [hδ]; field_simp
  have hMd : badConst g + 2 * Kl ≤ 1 / (32 * δ) := by
    have : badConst g + 2 * Kl ≤ M / 4 := by rw [hM, bigM]; linarith
    rw [hMδ] at this
    calc _ ≤ 1 / (8 * δ) / 4 := this
      _ = 1 / (32 * δ) := by field_simp; ring
  rw [show 1 + δ - 1 = δ by ring] at h
  calc _ ≤ 1 / δ + badConst g + Kl * Real.log 3 := h
    _ ≤ 1 / δ + 1 / (32 * δ) := by linarith
    _ = (33 / 32) / δ := by field_simp; ring

/-- **Case B** (a non-real zero with `|γ| < 1/(20 M log(3+|γ|))`): the conjugate pair forces
`β < 1 - 1/(2000 M)`. -/
theorem caseB (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (hKl : 0 < Kl) (hP : LocalPF Φ g Kl W) {ρ : ℂ}
    (hρ : rankinOf Φ g ρ = 0) (hγ0 : ρ.im ≠ 0)
    (hsmall : |ρ.im| < 1 / (20 * bigM g Kl * Real.log (3 + |ρ.im|))) :
    ρ.re < 1 - 1 / (2000 * bigM g Kl) := by
  set M := bigM g Kl with hM
  have hM1 : 1 ≤ M := one_le_bigM hKl
  have hL1 : 1 ≤ Real.log (3 + |ρ.im|) := one_le_logT ρ.im
  obtain ⟨hβ1, hρ1, hHρ⟩ := rankinOf_zero_facts hB g hρ
  set δ : ℝ := 1 / (8 * M) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 8 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hγδ : |ρ.im| ≤ 2 / 5 * δ := by
    have h1 : 1 / (20 * M * Real.log (3 + |ρ.im|)) ≤ 1 / (20 * M) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 1 / (20 * M) = 2 / 5 * δ := by rw [hδ]; field_simp; ring
    linarith
  by_contra hcon
  push Not at hcon
  have hβδ : 1 - ρ.re ≤ δ / 250 := by
    have : 1 / (2000 * M) = δ / 250 := by rw [hδ]; field_simp; ring
    linarith
  have hγ10 : |ρ.im| ≤ 1 / 10 := by linarith
  set σ := 1 + δ with hσ
  have hσ1 : 1 < σ := by linarith
  -- the two zeros `ρ`, `ρ̄` in the window at height `0`
  have hρW : ρ ∈ W 0 := mem_W0 hP hHρ (by linarith) hβ1 hγ10
  have hHc : poleRemovedExt Φ g ((starRingEnd ℂ) ρ) = 0 := by
    rw [poleRemovedExt_conj hB g hρ1, hHρ, map_zero]
  have hcW : (starRingEnd ℂ) ρ ∈ W 0 :=
    mem_W0 hP hHc (by rw [Complex.conj_re]; linarith) (by rw [Complex.conj_re]; exact hβ1)
      (by rw [Complex.conj_im, abs_neg]; exact hγ10)
  have hne : ρ ≠ (starRingEnd ℂ) ρ := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    exact hγ0 (by linarith)
  have hsub : ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ) ⊆ W 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hρW
    · rw [Finset.mem_singleton.mp hx]; exact hcW
  have hlow := hP.sum_le hB (T := 0) (z := (σ : ℂ)) (by simpa using hσ1) hsub
  rw [Finset.sum_pair hne] at hlow
  have ht1 := hP.le_re_term_real hB hρW hσ1
  have ht2 := hP.le_re_term_real hB hcW hσ1
  rw [Complex.conj_re, Complex.conj_im, neg_sq] at ht2
  have hup := re_zsum_le hΦ hB hRP hKl hP
  rw [← hM, ← hδ] at hup
  -- the contradiction
  set x := σ - ρ.re with hx
  have hx1 : δ ≤ x := by rw [hx, hσ]; linarith
  have hx2 : x ≤ 251 / 250 * δ := by rw [hx, hσ]; linarith
  have hγ2 : ρ.im ^ 2 ≤ (2 / 5 * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγδ 2
  have hxpos : 0 < x := by linarith
  have hden : 0 < x ^ 2 + ρ.im ^ 2 := by positivity
  have key : 2 * (x / (x ^ 2 + ρ.im ^ 2)) ≤ 33 / 32 / δ := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ hden hδpos] at key
  nlinarith

/-- **Case C**: two distinct real zeros cannot both satisfy `β ≥ 1 - 1/(2000 M)`. -/
theorem caseC (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (hKl : 0 < Kl) (hP : LocalPF Φ g Kl W) {s₁ s₂ : ℂ}
    (h₁ : rankinOf Φ g s₁ = 0) (h₂ : rankinOf Φ g s₂ = 0) (him₁ : s₁.im = 0)
    (him₂ : s₂.im = 0) (hre₁ : 1 - 1 / (2000 * bigM g Kl) ≤ s₁.re)
    (hre₂ : 1 - 1 / (2000 * bigM g Kl) ≤ s₂.re) : s₁ = s₂ := by
  set M := bigM g Kl with hM
  have hM1 : 1 ≤ M := one_le_bigM hKl
  by_contra hne
  obtain ⟨hβ1, -, hH1⟩ := rankinOf_zero_facts hB g h₁
  obtain ⟨hβ2, -, hH2⟩ := rankinOf_zero_facts hB g h₂
  set δ : ℝ := 1 / (8 * M) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 8 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h250 : 1 / (2000 * M) = δ / 250 := by rw [hδ]; field_simp; ring
  set σ := 1 + δ with hσ
  have hσ1 : 1 < σ := by linarith
  have hW1 : s₁ ∈ W 0 := mem_W0 hP hH1 (by linarith) hβ1 (by rw [him₁]; norm_num)
  have hW2 : s₂ ∈ W 0 := mem_W0 hP hH2 (by linarith) hβ2 (by rw [him₂]; norm_num)
  have hsub : ({s₁, s₂} : Finset ℂ) ⊆ W 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hW1
    · rw [Finset.mem_singleton.mp hx]; exact hW2
  have hlow := hP.sum_le hB (T := 0) (z := (σ : ℂ)) (by simpa using hσ1) hsub
  rw [Finset.sum_pair hne] at hlow
  have ht1 := hP.le_re_term_real hB hW1 hσ1
  have ht2 := hP.le_re_term_real hB hW2 hσ1
  rw [him₁, zero_pow two_ne_zero, add_zero] at ht1
  rw [him₂, zero_pow two_ne_zero, add_zero] at ht2
  have hup := re_zsum_le hΦ hB hRP hKl hP
  rw [← hM, ← hδ] at hup
  have hx1 : δ ≤ σ - s₁.re := by rw [hσ]; linarith
  have hx2 : σ - s₁.re ≤ 251 / 250 * δ := by rw [hσ]; linarith
  have hy1 : δ ≤ σ - s₂.re := by rw [hσ]; linarith
  have hy2 : σ - s₂.re ≤ 251 / 250 * δ := by rw [hσ]; linarith
  have e1 : (σ - s₁.re) / (σ - s₁.re) ^ 2 = 1 / (σ - s₁.re) := by
    field_simp
  have e2 : (σ - s₂.re) / (σ - s₂.re) ^ 2 = 1 / (σ - s₂.re) := by
    field_simp
  rw [e1] at ht1
  rw [e2] at ht2
  have hl1 : 250 / 251 / δ ≤ 1 / (σ - s₁.re) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hl2 : 250 / 251 / δ ≤ 1 / (σ - s₂.re) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have : 2 * (250 / 251 / δ) ≤ 33 / 32 / δ := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ hδpos hδpos] at this
  nlinarith

end Cases

/-! ### The theorem -/

/-- The zeros of `F` in `σ ≥ 1 - b/log(3+|t|)`: real, `< 1`, and at most one. -/
theorem rankin_zero_region (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2000 ∧
      (∀ ρ : ℂ, rankinOf Φ g ρ = 0 → 1 - b / Real.log (3 + |ρ.im|) ≤ ρ.re →
        ρ.im = 0 ∧ ρ.re < 1) ∧
      (∀ s₁ s₂ : ℂ, rankinOf Φ g s₁ = 0 → rankinOf Φ g s₂ = 0 →
        1 - b / Real.log (3 + |s₁.im|) ≤ s₁.re → 1 - b / Real.log (3 + |s₂.im|) ≤ s₂.re →
        s₁ = s₂) := by
  obtain ⟨Kl, hKl, W, hP⟩ := exists_localPF hB g
  set M := bigM g Kl with hM
  have hM1 : 1 ≤ M := one_le_bigM hKl
  refine ⟨1 / (2000 * M), by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith),
    ?_, ?_⟩
  · intro ρ hρ hreg
    have hL1 : 1 ≤ Real.log (3 + |ρ.im|) := one_le_logT ρ.im
    have hb' : 1 / (2000 * M) / Real.log (3 + |ρ.im|) =
        1 / (2000 * M * Real.log (3 + |ρ.im|)) := by rw [div_div]
    have hb'' : 1 / (2000 * M) / Real.log (3 + |ρ.im|) ≤ 1 / (2000 * M) :=
      div_le_self (by positivity) hL1
    have him : ρ.im = 0 := by
      by_contra hγ
      rcases le_or_gt (1 / (20 * M * Real.log (3 + |ρ.im|))) |ρ.im| with hbig | hsmall
      · have := caseA hΦ hB hRP hKl hP hρ hbig
        rw [← hM] at this
        linarith
      · have := caseB hΦ hB hRP hKl hP hρ hγ hsmall
        rw [← hM] at this
        linarith
    refine ⟨him, ?_⟩
    obtain ⟨hβ1, hρ1, -⟩ := rankinOf_zero_facts hB g hρ
    rcases lt_or_eq_of_le hβ1 with h | h
    · exact h
    · exact absurd (Complex.ext (by rw [h, one_re]) (by rw [him, one_im])) hρ1
  · intro s₁ s₂ h₁ h₂ hr₁ hr₂
    have hreal : ∀ ρ : ℂ, rankinOf Φ g ρ = 0 → 1 - 1 / (2000 * M) / Real.log (3 + |ρ.im|) ≤ ρ.re →
        ρ.im = 0 := by
      intro ρ hρ hreg
      by_contra hγ
      have hL1 : 1 ≤ Real.log (3 + |ρ.im|) := one_le_logT ρ.im
      have hb' : 1 / (2000 * M) / Real.log (3 + |ρ.im|) =
          1 / (2000 * M * Real.log (3 + |ρ.im|)) := by rw [div_div]
      have hb'' : 1 / (2000 * M) / Real.log (3 + |ρ.im|) ≤ 1 / (2000 * M) :=
        div_le_self (by positivity) hL1
      rcases le_or_gt (1 / (20 * M * Real.log (3 + |ρ.im|))) |ρ.im| with hbig | hsmall
      · have := caseA hΦ hB hRP hKl hP hρ hbig
        rw [← hM] at this
        linarith
      · have := caseB hΦ hB hRP hKl hP hρ hγ hsmall
        rw [← hM] at this
        linarith
    have him₁ := hreal s₁ h₁ hr₁
    have him₂ := hreal s₂ h₂ hr₂
    have hr₁' : 1 - 1 / (2000 * M) ≤ s₁.re := by
      rw [him₁, abs_zero, add_zero] at hr₁
      have : 1 / (2000 * M) / Real.log 3 ≤ 1 / (2000 * M) :=
        div_le_self (by positivity) one_le_log_three
      linarith
    have hr₂' : 1 - 1 / (2000 * M) ≤ s₂.re := by
      rw [him₂, abs_zero, add_zero] at hr₂
      have : 1 / (2000 * M) / Real.log 3 ≤ 1 / (2000 * M) :=
        div_le_self (by positivity) one_le_log_three
      linarith
    exact caseC hΦ hB hRP hKl hP h₁ h₂ him₁ him₂ hr₁' hr₂'

/-- **At most one exceptional zero, for an arbitrary parameter system** (Humphries–Thorner,
Theorem 2.1(1), with `n = 2`, `F = ℚ`): from `IsFormParameterSystem Φ`, the components
`localReal`, `localRoots`, `entire`, `convexity`, `rankinPole` of `SymSquareBase Φ`, and Deligne's
bound `RamanujanPetersson.norm_satake_le_one`. -/
theorem exists_eq_zero_unique_of_symSquareBase (hΦ : IsFormParameterSystem Φ)
    (hB : SymSquareBase Φ) (hRP : RamanujanPetersson) :
    ∀ g : HolomorphicNewform, ∃ b : ℝ, 0 < b ∧
      ∀ s₁ s₂ : ℂ, 1 - b / Real.log (3 + |s₁.im|) ≤ s₁.re →
        1 - b / Real.log (3 + |s₂.im|) ≤ s₂.re →
        riemannZeta s₁ * symmetricSquareLOf Φ g s₁ = 0 →
        riemannZeta s₂ * symmetricSquareLOf Φ g s₂ = 0 → s₁ = s₂ ∧ s₁.im = 0 ∧ s₁.re < 1 := by
  intro g
  obtain ⟨b, hb, -, hreal, huniq⟩ := rankin_zero_region hΦ hB hRP g
  refine ⟨b, hb, fun s₁ s₂ hr₁ hr₂ h₁ h₂ => ?_⟩
  have h₁' : rankinOf Φ g s₁ = 0 := h₁
  have h₂' : rankinOf Φ g s₂ = 0 := h₂
  exact ⟨huniq s₁ s₂ h₁' h₂' hr₁ hr₂, hreal s₁ h₁' hr₁⟩

end AnalyticRankExpDecay.RankinSelberg

end
