module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.Shimura.Theta
import Mathlib.Tactic.Lemma

/-!
# The half-integral weight Eisenstein series in its region of absolute convergence

For `4 ∣ N` and odd `n ≥ 3`, `E(z, s) = ∑_{(c, d)} conj(j(c, d; z))^{-n} (Im z / |cz + d|²)^s`
(`shimuraEis`), summed over `N ∣ c`, `d > 0`, `gcd(c, d) = 1`. Since
`|j(c, d; z)| = |cz + d|^{1/2}`, the terms are bounded by those of the real-analytic Eisenstein
series `∑ y^σ |cz + d|^{-2σ - n/2}`, which converges locally uniformly for `Re s > 2`. For
`γ ∈ Γ₀(N)` the bottom rows of `γ'γ`, `γ' ∈ Γ_∞ \ Γ₀(N)`, run once over the pairs up to sign, and
Shimura's cocycle relation for `j` gives the transformation law.

## Main results

* `continuous_shimuraEis`: `z ↦ E(z, s)` is continuous for `Re s > 2`.
* `shimuraEis_smul`: `E(γz, s) = conj(j(γ, z))^n E(z, s)` for `γ ∈ Γ₀(N)`.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 3.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura

variable {N : ℕ} {n : ℤ}

/-! ### Elementary facts about the terms -/

private lemma linear_ne_zero {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) (z : ℍ) :
    (c : ℂ) * (z : ℂ) + d ≠ 0 := by
  intro hz
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  have hzim : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  rcases mul_eq_zero.mp him with hc | hc
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add] at hre
    have hd' : d = 0 := by exact_mod_cast hre
    rcases h with h | h <;> simp_all
  · exact hzim hc

private lemma linear_ne_zero_of_pos {c d : ℤ} (hd : 0 < d) (z : ℍ) :
    (c : ℂ) * (z : ℂ) + d ≠ 0 :=
  linear_ne_zero (Or.inr hd.ne') z

private lemma linear_mem_slitPlane {c d : ℤ} (hd : 0 < d) (z : ℍ) :
    (c : ℂ) * (z : ℂ) + d ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne c 0 with rfl | hc
  · left
    simpa using (show (0 : ℝ) < d by exact_mod_cast hd)
  · right
    simp [hc, z.im_pos.ne']

private lemma imRow_pos {p : ℤ × ℤ} (hp : 0 < p.2) (z : ℍ) : 0 < imRow p z :=
  div_pos z.im_pos (Complex.normSq_pos.mpr (linear_ne_zero_of_pos hp z))

private lemma norm_multJ (c d : ℤ) : ‖multJ c d‖ = 0 ∨ ‖multJ c d‖ = 1 := by
  have h1 : ‖((TauCeti.kroneckerSym c d : ℤ) : ℂ)‖ = 0 ∨
      ‖((TauCeti.kroneckerSym c d : ℤ) : ℂ)‖ = 1 := by
    rcases TauCeti.kroneckerSym_trichotomy c d with h | h | h <;> simp [h]
  have h2 : ‖(shimuraEps d)⁻¹‖ = 0 ∨ ‖(shimuraEps d)⁻¹‖ = 1 := by
    unfold shimuraEps
    split_ifs <;> simp
  rw [multJ, norm_mul]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- `|conj(j)^{-n} Im(γz)^s| ≤ |cz + d|^{-n/2} Im(γz)^{Re s}`. -/
private lemma norm_eisTerm_le (hn : 1 ≤ n) (s : ℂ) (z : ℍ) {p : ℤ × ℤ} (hp : 0 < p.2) :
    ‖eisTerm n s z p‖ ≤ ‖(p.1 : ℂ) * z + p.2‖ ^ (-(n / 2 : ℝ)) * imRow p z ^ s.re := by
  have hL := linear_ne_zero_of_pos (c := p.1) hp z
  have hLpos : 0 < ‖(p.1 : ℂ) * z + p.2‖ := norm_pos_iff.mpr hL
  unfold eisTerm
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (imRow_pos hp z)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (imRow_pos hp z).le _)
  rw [norm_zpow, Complex.norm_conj, pairJ, norm_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  rcases norm_multJ p.1 p.2 with h | h
  · rw [h, zero_mul, zero_zpow _ (by omega)]
    exact Real.rpow_nonneg hLpos.le _
  · rw [h, one_mul, ← Real.rpow_intCast, ← Real.rpow_mul hLpos.le]
    apply le_of_eq
    congr 1
    push_cast
    ring

/-- `|cz + d|^{-n/2} Im(γz)^σ = y^σ |cz + d|^{-(2σ + n/2)}`. -/
private lemma bound_eq {p : ℤ × ℤ} (hp : 0 < p.2) (z : ℍ) (σ : ℝ) :
    ‖(p.1 : ℂ) * z + p.2‖ ^ (-(n / 2 : ℝ)) * imRow p z ^ σ =
      z.im ^ σ * ‖(p.1 : ℂ) * z + p.2‖ ^ (-(2 * σ + n / 2)) := by
  have hL := linear_ne_zero_of_pos (c := p.1) hp z
  have hLpos : 0 < ‖(p.1 : ℂ) * z + p.2‖ := norm_pos_iff.mpr hL
  have him : imRow p z = z.im * ‖(p.1 : ℂ) * z + p.2‖ ^ (-2 : ℝ) := by
    rw [imRow, Complex.normSq_eq_norm_sq, div_eq_mul_inv, Real.rpow_neg hLpos.le]
    norm_cast
  rw [him, Real.mul_rpow z.im_pos.le (Real.rpow_nonneg hLpos.le _), ← Real.rpow_mul hLpos.le,
    mul_left_comm, ← Real.rpow_add hLpos]
  congr 2
  ring

/-- The bound by the level-one lattice sum. -/
private lemma bound_le (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) (z : ℍ) {p : ℤ × ℤ} (hp : 0 < p.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hρz : ρ ≤ EisensteinSeries.r z) :
    ‖(p.1 : ℂ) * z + p.2‖ ^ (-(n / 2 : ℝ)) * imRow p z ^ σ ≤
      z.im ^ σ * (ρ ^ (-(2 * σ + n / 2)) * ‖(![p.1, p.2] : Fin 2 → ℤ)‖ ^ (-(2 * σ + n / 2))) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have hk : 0 ≤ 2 * σ + n / 2 := by positivity
  rw [bound_eq hp z σ]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg z.im_pos.le _)
  have h := EisensteinSeries.summand_bound z hk ![p.1, p.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
  exact Real.rpow_le_rpow_of_nonpos hρ hρz (neg_nonpos.mpr hk)

private lemma summable_vec {k : ℝ} (hk : 2 < k) :
    Summable (fun p : eisPairs N => ‖(![p.1.1, p.1.2] : Fin 2 → ℤ)‖ ^ (-k)) := by
  have hinj : Function.Injective (fun p : eisPairs N => (![p.1.1, p.1.2] : Fin 2 → ℤ)) := by
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  exact (EisensteinSeries.summable_one_div_norm_rpow hk).comp_injective hinj

private lemma continuous_eisTerm (n : ℤ) (s : ℂ) {p : ℤ × ℤ} (hp : 0 < p.2) :
    Continuous (fun z : ℍ => eisTerm n s z p) := by
  have hL : Continuous (fun z : ℍ => (p.1 : ℂ) * (z : ℂ) + p.2) :=
    (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  have him : Continuous (fun z : ℍ => imRow p z) :=
    UpperHalfPlane.continuous_im.div (Complex.continuous_normSq.comp hL)
      (fun z => (Complex.normSq_pos.mpr (linear_ne_zero_of_pos hp z)).ne')
  have h2 : Continuous (fun z : ℍ => ((imRow p z : ℝ) : ℂ) ^ s) :=
    (Complex.continuous_ofReal.comp him).cpow continuous_const
      (fun z => Complex.ofReal_mem_slitPlane.mpr (imRow_pos hp z))
  have h1 : Continuous (fun z : ℍ => (starRingEnd ℂ (pairJ p.1 p.2 z)) ^ (-n)) := by
    by_cases hm : multJ p.1 p.2 = 0
    · simp only [pairJ, hm, zero_mul, map_zero]
      exact continuous_const
    · have hc : Continuous (fun z : ℍ => pairJ p.1 p.2 z) :=
        continuous_const.mul (hL.cpow continuous_const (fun z => linear_mem_slitPlane hp z))
      refine (Complex.continuous_conj.comp hc).zpow₀ (-n) (fun z => Or.inl ?_)
      simp only [Function.comp_apply, map_ne_zero, pairJ]
      refine mul_ne_zero hm (fun h => linear_ne_zero_of_pos (c := p.1) hp z ?_)
      exact ((Complex.cpow_eq_zero_iff _ _).mp h).1
  exact h1.mul h2

theorem continuous_shimuraEis (hn : 1 ≤ n) {s : ℂ} (hs : 2 < s.re) :
    Continuous (shimuraEis N n s) := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  set A : ℝ := |z0.re| + 1 with hA
  set B : ℝ := z0.im / 2 with hB
  set C : ℝ := z0.im + 1 with hC
  have hB0 : 0 < B := by rw [hB]; linarith [z0.im_pos]
  set U : Set ℍ := {z | |z.re| < A ∧ B < z.im ∧ z.im < C} with hU
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const))
  have hmem : z0 ∈ U := ⟨by rw [hA]; linarith, by rw [hB]; linarith [z0.im_pos],
    by rw [hC]; linarith⟩
  set k : ℝ := 2 * s.re + n / 2 with hk
  have hk2 : 2 < k := by rw [hk]; linarith
  set ρ : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB0⟩ with hρ
  have hcont : ContinuousOn (fun z => ∑' p : eisPairs N, eisTerm n s z p) U := by
    refine continuousOn_tsum (u := fun p : eisPairs N =>
      C ^ s.re * (ρ ^ (-k) * ‖(![p.1.1, p.1.2] : Fin 2 → ℤ)‖ ^ (-k)))
      (fun p => (continuous_eisTerm n s p.2.2.1).continuousOn)
      (((summable_vec hk2).mul_left _).mul_left _) (fun p z hz => ?_)
    have hzs : z ∈ verticalStrip A B :=
      (UpperHalfPlane.mem_verticalStrip_iff A B z).mpr ⟨hz.1.le, hz.2.1.le⟩
    refine (norm_eisTerm_le hn s z p.2.2.1).trans
      ((bound_le hn (by linarith) z p.2.2.1 (EisensteinSeries.r_pos _)
        (EisensteinSeries.r_lower_bound_on_verticalStrip z hB0 hzs)).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow z.im_pos.le hz.2.2.le (by linarith))
      (mul_nonneg (Real.rpow_nonneg (EisensteinSeries.r_pos _).le _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  exact hcont.continuousAt (hUo.mem_nhds hmem)

/-! ### The transformation law -/

private lemma mem_gamma0_iff_dvd {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ CongruenceSubgroup.Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The row action `(x, y) ↦ (x, y) γ`. -/
private def rowAct (γ : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

/-- The sign normalization `(x, y) ↦ ±(x, y)` with positive second entry. -/
private def rowNorm (p : ℤ × ℤ) : ℤ × ℤ := if 0 < p.2 then p else -p

private lemma rowNorm_cases (p : ℤ × ℤ) : rowNorm p = p ∨ rowNorm p = -p := by
  unfold rowNorm
  split_ifs <;> simp

private lemma rowNorm_of_pos {p : ℤ × ℤ} (hp : 0 < p.2) : rowNorm p = p := by
  simp [rowNorm, hp]

private lemma rowNorm_neg_of_pos {p : ℤ × ℤ} (hp : 0 < p.2) : rowNorm (-p) = p := by
  unfold rowNorm
  split_ifs with h
  · simp only [Prod.snd_neg] at h
    omega
  · exact neg_neg p

private lemma rowAct_neg (γ : SL(2, ℤ)) (p : ℤ × ℤ) : rowAct γ (-p) = -rowAct γ p := by
  simp only [rowAct, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]
  congr 1 <;> ring

private lemma rowAct_inv_rowAct (γ : SL(2, ℤ)) (p : ℤ × ℤ) : rowAct γ⁻¹ (rowAct γ p) = p := by
  obtain ⟨h1, h2, h3, h4⟩ := sl2_inv_entries γ
  have hd := sl_det_eq_one γ
  simp only [rowAct, h1, h2, h3, h4]
  ext
  · linear_combination p.1 * hd
  · linear_combination p.2 * hd

private lemma rowAct_rowAct_inv (γ : SL(2, ℤ)) (p : ℤ × ℤ) : rowAct γ (rowAct γ⁻¹ p) = p := by
  obtain ⟨h1, h2, h3, h4⟩ := sl2_inv_entries γ
  have hd := sl_det_eq_one γ
  simp only [rowAct, h1, h2, h3, h4]
  ext
  · linear_combination p.1 * hd
  · linear_combination p.2 * hd

/-- Rows divisible by `N` in the first entry with coprime entries. -/
private def RowP (N : ℕ) (p : ℤ × ℤ) : Prop := (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2

private lemma rowP_rowAct {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) {p : ℤ × ℤ}
    (hp : RowP N p) : RowP N (rowAct γ p) := by
  have hc := mem_gamma0_iff_dvd.mp hγ
  have hd := sl_det_eq_one γ
  obtain ⟨hN, u, v, huv⟩ := hp
  refine ⟨dvd_add (dvd_mul_of_dvd_left hN _) (dvd_mul_of_dvd_right hc _), ?_⟩
  refine ⟨u * γ 1 1 - v * γ 0 1, -(u * γ 1 0) + v * γ 0 0, ?_⟩
  simp only [rowAct]
  linear_combination (u * p.1 + v * p.2) * hd + huv

private lemma rowP_neg {p : ℤ × ℤ} (hp : RowP N p) : RowP N (-p) :=
  ⟨by simpa using hp.1, by simpa using hp.2.neg_neg⟩

private lemma snd_ne_zero (hN : 4 ∣ N) {p : ℤ × ℤ} (hp : RowP N p) : p.2 ≠ 0 := by
  intro h0
  have hu : IsUnit p.1 := by
    have := hp.2
    rw [h0] at this
    exact isCoprime_zero_right.mp this
  have h1 : (N : ℤ) ∣ 1 := (hp.1.trans hu.dvd)
  have h4 : (4 : ℤ) ∣ 1 := (Int.natCast_dvd_natCast.mpr hN).trans h1
  omega

private lemma rowNorm_mem (hN : 4 ∣ N) {p : ℤ × ℤ} (hp : RowP N p) :
    rowNorm p ∈ eisPairs N := by
  have h2 := snd_ne_zero hN hp
  unfold rowNorm
  split_ifs with h
  · exact ⟨hp.1, h, hp.2⟩
  · have hn := rowP_neg hp
    exact ⟨hn.1, by simp; omega, hn.2⟩

private lemma rowP_of_mem {p : ℤ × ℤ} (hp : p ∈ eisPairs N) : RowP N p := ⟨hp.1, hp.2.2⟩

private lemma inv_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    γ⁻¹ ∈ CongruenceSubgroup.Gamma0 N := inv_mem hγ

/-- `p ↦ ±p γ` is a bijection of `eisPairs N`. -/
private def rowEquiv (hN : 4 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    eisPairs N ≃ eisPairs N where
  toFun p := ⟨rowNorm (rowAct γ p), rowNorm_mem hN (rowP_rowAct hγ (rowP_of_mem p.2))⟩
  invFun p := ⟨rowNorm (rowAct γ⁻¹ p),
    rowNorm_mem hN (rowP_rowAct (inv_mem_gamma0 hγ) (rowP_of_mem p.2))⟩
  left_inv p := by
    apply Subtype.ext
    simp only
    rcases rowNorm_cases (rowAct γ p.1) with h | h <;> rw [h]
    · rw [rowAct_inv_rowAct, rowNorm_of_pos p.2.2.1]
    · rw [rowAct_neg, rowAct_inv_rowAct, rowNorm_neg_of_pos p.2.2.1]
  right_inv p := by
    apply Subtype.ext
    simp only
    rcases rowNorm_cases (rowAct γ⁻¹ p.1) with h | h <;> rw [h]
    · rw [rowAct_rowAct_inv, rowNorm_of_pos p.2.2.1]
    · rw [rowAct_neg, rowAct_rowAct_inv, rowNorm_neg_of_pos p.2.2.1]

private lemma pairJ_rowNorm (hN : 4 ∣ N) {p : ℤ × ℤ} (hp : RowP N p) (z : ℍ) :
    pairJ (rowNorm p).1 (rowNorm p).2 z = pairJ p.1 p.2 z := by
  rcases rowNorm_cases p with h | h <;> rw [h]
  simp only [Prod.fst_neg, Prod.snd_neg]
  exact pairJ_neg ((Int.natCast_dvd_natCast.mpr hN).trans hp.1) hp.2 z

private lemma imRow_rowNorm (p : ℤ × ℤ) (z : ℍ) : imRow (rowNorm p) z = imRow p z := by
  rcases rowNorm_cases p with h | h <;> rw [h]
  simp only [imRow, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  rw [show -(p.1 : ℂ) * (z : ℂ) + -(p.2 : ℂ) = -((p.1 : ℂ) * (z : ℂ) + p.2) by ring,
    Complex.normSq_neg]

private lemma imRow_eq_im_smul {δ : SL(2, ℤ)} (z : ℍ) :
    imRow (δ 1 0, δ 1 1) z = (δ • z).im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  rfl

private lemma mul_entries (δ γ : SL(2, ℤ)) :
    (δ * γ : SL(2, ℤ)) 1 0 = δ 1 0 * γ 0 0 + δ 1 1 * γ 1 0 ∧
      (δ * γ : SL(2, ℤ)) 1 1 = δ 1 0 * γ 0 1 + δ 1 1 * γ 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma eisTerm_smul (hN : 4 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (s : ℂ) (z : ℍ) {p : ℤ × ℤ} (hp : p ∈ eisPairs N) :
    eisTerm n s (γ • z) p =
      (starRingEnd ℂ (shimuraJ γ z)) ^ n * eisTerm n s z (rowNorm (rowAct γ p)) := by
  have hN4 : ((4 : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hN
  have h4 : ∀ x : SL(2, ℤ), x ∈ CongruenceSubgroup.Gamma0 N →
      x ∈ CongruenceSubgroup.Gamma0 4 := fun x hx =>
    mem_gamma0_iff_dvd.mpr (hN4.trans (mem_gamma0_iff_dvd.mp hx))
  obtain ⟨δ, -, hδ⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show (![p.1, p.2] : Fin 2 → ℤ) ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} by
      simpa using hp.2.2)
  have hδ0 : δ 1 0 = p.1 := by simpa using congrFun hδ 0
  have hδ1 : δ 1 1 = p.2 := by simpa using congrFun hδ 1
  have hδN : δ ∈ CongruenceSubgroup.Gamma0 N := mem_gamma0_iff_dvd.mpr (hδ0 ▸ hp.1)
  have hcoc := shimuraJ_mul (h4 δ hδN) (h4 γ hγ) z
  obtain ⟨hm0, hm1⟩ := mul_entries δ γ
  have hrow : rowAct γ p = ((δ * γ : SL(2, ℤ)) 1 0, (δ * γ : SL(2, ℤ)) 1 1) := by
    rw [hm0, hm1, hδ0, hδ1]; rfl
  -- the multiplier
  have hJ : pairJ (rowNorm (rowAct γ p)).1 (rowNorm (rowAct γ p)).2 z =
      pairJ p.1 p.2 (γ • z) * shimuraJ γ z := by
    rw [pairJ_rowNorm hN (rowP_rowAct hγ (rowP_of_mem hp)), hrow]
    simpa [shimuraJ, hδ0, hδ1] using hcoc
  -- the imaginary part
  have hI : imRow (rowNorm (rowAct γ p)) z = imRow p (γ • z) := by
    rw [imRow_rowNorm, hrow, imRow_eq_im_smul, mul_smul, ← imRow_eq_im_smul, hδ0, hδ1]
  -- `j(γ, z) ≠ 0`
  have hJ0 : starRingEnd ℂ (shimuraJ γ z) ≠ 0 := by
    rw [map_ne_zero, ← norm_ne_zero_iff, norm_shimuraJ (h4 γ hγ) z]
    have hne : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      refine linear_ne_zero ?_ z
      by_contra hcon
      push Not at hcon
      have := sl_det_eq_one γ
      rw [hcon.1, hcon.2] at this
      simp at this
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _).ne'
  unfold eisTerm
  rw [hJ, hI, map_mul, mul_zpow, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_right_comm, ← zpow_add₀ hJ0, add_neg_cancel, zpow_zero, one_mul]

/-- The transformation law under `Γ₀(N)`. -/
theorem shimuraEis_smul (hN : 4 ∣ N) {s : ℂ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    shimuraEis N n s (γ • z) = (starRingEnd ℂ (shimuraJ γ z)) ^ n * shimuraEis N n s z := by
  unfold shimuraEis
  rw [tsum_congr (fun p : eisPairs N => eisTerm_smul (n := n) hN hγ s z p.2), tsum_mul_left]
  congr 1
  exact (rowEquiv hN hγ).tsum_eq (fun q : eisPairs N => eisTerm n s z q)


end AnalyticRankExpDecay.Shimura

end

end
