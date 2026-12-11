module

public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.Shimura.Theta
import Mathlib.Tactic.Lemma

/-!
# The Eisenstein series at a cusp: the bottom rows of `Γ₀(N) σ`

For `σ ∈ SL₂(ℤ)` with `σ = 1` or `σ₁₀ > 0`, the slashed series
`E_σ(z, s) = conj((σ₁₀ z + σ₁₁)^{1/2})^{-n} E(σz, s)` (`eisCusp`) is the sum over the bottom rows
`p = (c', d')` of `Γ₀(N) σ`, normalized by `c' > 0` or `(c', d') = (0, 1)` (`rowsPos N σ`), of
`ψ_σ(p) · conj((c'z + d')^{1/2})^{-n} (Im z/|c'z + d'|²)^s` (`seed`), with the multiplier
`ψ_σ(p) = conj((c/d) ε_d⁻¹)^{-n}` read at `(c, d) = p σ⁻¹` (`rowInv`). The map `q ↦ ±qσ` is a
bijection from the bottom rows of `Γ_∞ \ Γ₀(N)` to `rowsPos N σ`; for `(c, d) = pσ⁻¹`,
`cσz + d = (c'z + d')/(σ₁₀ z + σ₁₁)`, and the principal square root is multiplicative on such
quotients of points of `ℍ`.

The multiplier is periodic in `d'` with period `H c'`, `H = 64 N`: with `δ = σ T^H σ⁻¹ ∈ Γ₀(4)`,
Shimura's cocycle relation reduces this to `(-Hσ₁₀² / 1 + Hσ₁₀σ₀₀) = 1`. The file also defines the
Fourier data of `E_σ`: the period `H` (`cuspPeriod`), the Kloosterman-type sums
`K_σ(ℓ, c) = H⁻¹ ∑_{0 ≤ r < Hc, (c, r) ∈ rows} ψ_σ(c, r) e(ℓr/(Hc))` (`cuspK`), their Dirichlet
series `Z_σ(ℓ, s) = ∑_{c ≥ 1} K_σ(ℓ, c) c^{-(2s + n/2)}` (`cuspZ`), and the constant term
`ψ_σ(0, 1) y^s` (`cuspConst`).

## Main results

* `eisCusp_eq_tsum`: the expansion of `E_σ` over `rowsPos N σ`.
* `psiCusp_periodic`: the rows and the multiplier are periodic in `d'` with period `H c'`.
* `norm_psiCusp`: `|ψ_σ(p)| = 1` on the rows.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 2 (cusps and scaling matrices) and Ch. 3.
* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-- `p σ⁻¹` for a row vector `p`. -/
def rowInv (σ : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * σ 1 1 - p.2 * σ 1 0, -(p.1 * σ 0 1) + p.2 * σ 0 0)

/-- The normalized bottom rows of `Γ₀(N) σ`. -/
def rowsPos (N : ℕ) (σ : SL(2, ℤ)) : Set (ℤ × ℤ) :=
  {p | (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)) ∧ IsCoprime p.1 p.2 ∧ (N : ℤ) ∣ (rowInv σ p).1}

/-- The multiplier `ψ_σ(p) = conj((c/d) ε_d⁻¹)^{-n}`, `(c, d) = p σ⁻¹`. -/
def psiCusp (n : ℤ) (σ : SL(2, ℤ)) (p : ℤ × ℤ) : ℂ :=
  (starRingEnd ℂ (multJ (rowInv σ p).1 (rowInv σ p).2)) ^ (-n)

/-- The seed `conj((c'z + d')^{1/2})^{-n} (Im z / |c'z + d'|²)^s`. -/
def seed (n : ℤ) (s : ℂ) (z : ℍ) (p : ℤ × ℤ) : ℂ :=
  (starRingEnd ℂ (((p.1 : ℂ) * (z : ℂ) + p.2) ^ (1 / 2 : ℂ))) ^ (-n) *
    ((imRow p z : ℝ) : ℂ) ^ s

/-- The slashed Eisenstein series `E_σ(z, s) = conj((σ₁₀ z + σ₁₁)^{1/2})^{-n} E(σz, s)`. -/
def eisCusp (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (s : ℂ) (z : ℍ) : ℂ :=
  (starRingEnd ℂ ((((σ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((σ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ))) ^ (-n) *
    shimuraEis N n s (σ • z)

/-- The (non-minimal) period `H = 64 N` of every `E_σ`. -/
def cuspPeriod (N : ℕ) : ℕ := 64 * N

open Classical in
/-- `K_σ(ℓ, c) = H⁻¹ ∑_{0 ≤ r < Hc, (c, r) ∈ rows} ψ_σ(c, r) e(ℓr/(Hc))`. -/
def cuspK (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (ℓ : ℤ) (c : ℕ) : ℂ :=
  ((cuspPeriod N : ℂ))⁻¹ * ∑ r ∈ Finset.range (cuspPeriod N * c),
    if ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ then
      psiCusp n σ (c, r) *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * r / ((cuspPeriod N : ℂ) * c))
    else 0

/-- `Z_σ(ℓ, s) = ∑_{c ≥ 1} K_σ(ℓ, c) c^{-(2s + n/2)}`. -/
def cuspZ (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (ℓ : ℤ) (s : ℂ) : ℂ :=
  ∑' c : ℕ, cuspK N n σ ℓ (c + 1) * (((c + 1 : ℕ) : ℂ)) ^ (-(2 * s + n / 2))

open Classical in
/-- The term of the row `(0, 1)` (present iff the cusp `σ∞` is `Γ₀(N)`-equivalent to `∞`). -/
def cuspConst (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (s : ℂ) (z : ℍ) : ℂ :=
  if ((0 : ℤ), (1 : ℤ)) ∈ rowsPos N σ then psiCusp n σ (0, 1) * ((z.im : ℂ)) ^ s else 0

variable {N : ℕ} {n : ℤ}

/-! ### The principal square root and the action of `σ` on rows -/

/-- If `Im v > 0` and `Im (x v) ≥ 0`, then `arg x + arg v ∈ (-π, π]`. -/
private lemma arg_add_mem_of_im {x v : ℂ} (hv : 0 < v.im) (hxv : 0 ≤ (x * v).im) :
    x.arg + v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hv0 : 0 < v.arg := by
    rcases (Complex.arg_nonneg_iff.2 hv.le).lt_or_eq with h | h
    · exact h
    · have := Complex.norm_mul_sin_arg v
      rw [← h, Real.sin_zero, mul_zero] at this
      linarith
  have hvpi : v.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hv.ne')
  refine ⟨by linarith [Complex.neg_pi_lt_arg x], ?_⟩
  by_contra h'
  have h : Real.pi < x.arg + v.arg := lt_of_not_ge h'
  have hs : Real.sin (x.arg + v.arg) < 0 := by
    have h1 : 0 < Real.sin (x.arg + v.arg - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Complex.arg_le_pi x])
    rw [Real.sin_sub_pi] at h1
    linarith
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [Complex.arg_zero, zero_add] at h
    linarith
  have him : (x * v).im = ‖x‖ * ‖v‖ * Real.sin (x.arg + v.arg) := by
    rw [Real.sin_add, Complex.mul_im]
    nth_rewrite 1 [← Complex.norm_mul_cos_arg x]
    nth_rewrite 1 [← Complex.norm_mul_sin_arg v]
    nth_rewrite 1 [← Complex.norm_mul_sin_arg x]
    nth_rewrite 1 [← Complex.norm_mul_cos_arg v]
    ring
  have : 0 < ‖x‖ * ‖v‖ := by
    have hvn : v ≠ 0 := by rintro rfl; simp at hv
    positivity
  nlinarith

/-- The principal square root is multiplicative on `x · v` when `Im v > 0`, `Im (x v) ≥ 0`. -/
private lemma cpow_half_mul {x v : ℂ} (hv : 0 < v.im) (hxv : 0 ≤ (x * v).im) :
    (x * v) ^ (1 / 2 : ℂ) = x ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) :=
  Complex.mul_cpow (arg_add_mem_of_im hv hxv) _

/-- `q σ` for a row vector `q`. -/
private def rowMul (σ : SL(2, ℤ)) (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 * σ 0 0 + q.2 * σ 1 0, q.1 * σ 0 1 + q.2 * σ 1 1)

private lemma rowMul_rowInv (σ : SL(2, ℤ)) (p : ℤ × ℤ) : rowMul σ (rowInv σ p) = p := by
  have h := sl_det_eq_one σ
  ext
  · simp only [rowMul, rowInv]; linear_combination p.1 * h
  · simp only [rowMul, rowInv]; linear_combination p.2 * h

private lemma rowInv_rowMul (σ : SL(2, ℤ)) (q : ℤ × ℤ) : rowInv σ (rowMul σ q) = q := by
  have h := sl_det_eq_one σ
  ext
  · simp only [rowMul, rowInv]; linear_combination q.1 * h
  · simp only [rowMul, rowInv]; linear_combination q.2 * h

private lemma rowInv_neg (σ : SL(2, ℤ)) (p : ℤ × ℤ) : rowInv σ (-p) = -rowInv σ p := by
  ext <;> simp only [rowInv, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma rowMul_neg (σ : SL(2, ℤ)) (q : ℤ × ℤ) : rowMul σ (-q) = -rowMul σ q := by
  ext <;> simp only [rowMul, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma isCoprime_rowInv (σ : SL(2, ℤ)) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    IsCoprime (rowInv σ p).1 (rowInv σ p).2 := by
  obtain ⟨u, v, huv⟩ := hp
  have h := sl_det_eq_one σ
  refine ⟨u * σ 0 0 + v * σ 0 1, u * σ 1 0 + v * σ 1 1, ?_⟩
  simp only [rowInv]
  linear_combination (u * p.1 + v * p.2) * h + huv

private lemma isCoprime_rowMul (σ : SL(2, ℤ)) {q : ℤ × ℤ} (hq : IsCoprime q.1 q.2) :
    IsCoprime (rowMul σ q).1 (rowMul σ q).2 := by
  have h := isCoprime_rowInv σ⁻¹ hq
  have h2 := sl_det_eq_one σ
  have e : rowInv σ⁻¹ q = rowMul σ q := by
    simp only [rowInv, rowMul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ext <;> simp only <;> ring
  rwa [e] at h

private lemma coe_smul_SL (σ : SL(2, ℤ)) (z : ℍ) :
    ((σ • z : ℍ) : ℂ) = ((σ 0 0 : ℂ) * z + σ 0 1) / ((σ 1 0 : ℂ) * z + σ 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma denomRow_ne_zero (σ : SL(2, ℤ)) (z : ℍ) : (σ 1 0 : ℂ) * z + σ 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, zero_mul, add_zero, Complex.zero_im] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · have h1' : σ 1 0 = 0 := by exact_mod_cast h1
    have hre := congrArg Complex.re h
    simp only [h1', Int.cast_zero, zero_mul, zero_add, Complex.intCast_re,
      Complex.zero_re] at hre
    have h2 : σ 1 1 = 0 := by exact_mod_cast hre
    have := sl_det_eq_one σ
    rw [h1', h2] at this
    simp at this
  · exact z.im_ne_zero h1

/-- `(c z + d) (σ₁₀ z + σ₁₁) = c' z + d'` for `(c, d) = (c', d') σ⁻¹` (at `σ z`). -/
private lemma row_identity (σ : SL(2, ℤ)) (p : ℤ × ℤ) (z : ℍ) :
    (((rowInv σ p).1 : ℂ) * ((σ • z : ℍ) : ℂ) + (rowInv σ p).2) *
      ((σ 1 0 : ℂ) * z + σ 1 1) = (p.1 : ℂ) * z + p.2 := by
  have hv := denomRow_ne_zero σ z
  have h : ((σ 0 0 : ℂ) * σ 1 1 - σ 0 1 * σ 1 0) = 1 := by exact_mod_cast sl_det_eq_one σ
  rw [coe_smul_SL, add_mul, mul_assoc, div_mul_cancel₀ _ hv]
  simp only [rowInv]
  push_cast
  linear_combination ((p.1 : ℂ) * z + p.2) * h

/-- The square roots of the slash factor and of the row factor multiply. -/
private lemma sqrt_row {σ : SL(2, ℤ)} (hσ : 0 < σ 1 0 ∨ σ = 1) {p : ℤ × ℤ} (hp : 0 ≤ p.1)
    (z : ℍ) :
    ((σ 1 0 : ℂ) * z + σ 1 1) ^ (1 / 2 : ℂ) *
        (((rowInv σ p).1 : ℂ) * ((σ • z : ℍ) : ℂ) + (rowInv σ p).2) ^ (1 / 2 : ℂ) =
      ((p.1 : ℂ) * z + p.2) ^ (1 / 2 : ℂ) := by
  rcases hσ with hσ | rfl
  · have hv : 0 < ((σ 1 0 : ℂ) * z + σ 1 1).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        UpperHalfPlane.coe_im, zero_mul, add_zero]
      have : (0 : ℝ) < σ 1 0 := by exact_mod_cast hσ
      exact mul_pos this z.im_pos
    have hP : 0 ≤ ((((rowInv σ p).1 : ℂ) * ((σ • z : ℍ) : ℂ) + (rowInv σ p).2) *
        ((σ 1 0 : ℂ) * z + σ 1 1)).im := by
      rw [row_identity]
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        UpperHalfPlane.coe_im, zero_mul, add_zero]
      have : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp
      exact mul_nonneg this z.im_pos.le
    rw [← row_identity σ p z, cpow_half_mul hv hP, mul_comm]
  · simp [rowInv]

/-- `Im(σz) / |c σz + d|² = Im z / |c'z + d'|²`. -/
private lemma imRow_rowInv (σ : SL(2, ℤ)) (p : ℤ × ℤ) (z : ℍ) :
    imRow (rowInv σ p) (σ • z) = imRow p z := by
  have hv := denomRow_ne_zero σ z
  have h := congrArg Complex.normSq (row_identity σ p z)
  rw [map_mul] at h
  have hv' : Complex.normSq ((σ 1 0 : ℂ) * z + σ 1 1) ≠ 0 := by
    rwa [Ne, Complex.normSq_eq_zero]
  unfold imRow
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, ← h]
  field_simp

/-! ### The bijection `rowsPos N σ ≃ eisPairs N` -/

/-- Normalize a row by a positive second coordinate. -/
private def rowNormSnd (x : ℤ × ℤ) : ℤ × ℤ := if 0 < x.2 then x else -x

/-- Normalize a row by a positive first coordinate, or `(0, d)` with `d > 0`. -/
private def rowNormFst (x : ℤ × ℤ) : ℤ × ℤ := if 0 < x.1 ∨ (x.1 = 0 ∧ 0 < x.2) then x else -x

private lemma rowNormSnd_eq (x : ℤ × ℤ) : rowNormSnd x = x ∨ rowNormSnd x = -x := by
  unfold rowNormSnd; split_ifs <;> simp

private lemma rowNormFst_eq (x : ℤ × ℤ) : rowNormFst x = x ∨ rowNormFst x = -x := by
  unfold rowNormFst; split_ifs <;> simp

private lemma rowNormSnd_of_pos {x : ℤ × ℤ} (h : 0 < x.2) : rowNormSnd x = x :=
  ite_eq_left_iff.2 fun h' => absurd h h'

private lemma rowNormSnd_neg_of_pos {x : ℤ × ℤ} (h : 0 < x.2) : rowNormSnd (-x) = x := by
  unfold rowNormSnd
  split_ifs with h'
  · simp only [Prod.snd_neg] at h'
    omega
  · simp

private lemma rowNormFst_of {x : ℤ × ℤ} (h : 0 < x.1 ∨ (x.1 = 0 ∧ 0 < x.2)) : rowNormFst x = x :=
  ite_eq_left_iff.2 fun h' => absurd h h'

private lemma rowNormFst_neg_of {x : ℤ × ℤ} (h : 0 < x.1 ∨ (x.1 = 0 ∧ 0 < x.2)) :
    rowNormFst (-x) = x := by
  unfold rowNormFst
  split_ifs with h'
  · simp only [Prod.fst_neg, Prod.snd_neg] at h'
    omega
  · simp

private lemma rowNormFst_spec {x : ℤ × ℤ} (h : x.1 ≠ 0 ∨ x.2 ≠ 0) :
    0 < (rowNormFst x).1 ∨ ((rowNormFst x).1 = 0 ∧ 0 < (rowNormFst x).2) := by
  unfold rowNormFst
  split_ifs with h1
  · exact h1
  · simp only [Prod.fst_neg, Prod.snd_neg]
    omega

private lemma rowNormSnd_pos {x : ℤ × ℤ} (h : x.2 ≠ 0) : 0 < (rowNormSnd x).2 := by
  unfold rowNormSnd
  split_ifs with h1
  · exact h1
  · simp only [Prod.snd_neg]
    omega

private lemma snd_ne_zero (hN : 4 ∣ N) {x : ℤ × ℤ} (hx : (N : ℤ) ∣ x.1)
    (hc : IsCoprime x.1 x.2) : x.2 ≠ 0 := by
  intro h0
  rw [h0, isCoprime_zero_right] at hc
  have hu : IsUnit (N : ℤ) := isUnit_of_dvd_unit hx hc
  rw [Int.isUnit_iff] at hu
  omega

/-- `p ↦ ±p σ⁻¹`: the bijection between the rows of `Γ₀(N) σ` and those of `Γ₀(N)`. -/
private def rowsEquiv (hN : 4 ∣ N) (σ : SL(2, ℤ)) : rowsPos N σ ≃ eisPairs N where
  toFun p := ⟨rowNormSnd (rowInv σ p), by
    obtain ⟨-, hc, hd⟩ := p.2
    have hc' := isCoprime_rowInv σ hc
    refine ⟨?_, rowNormSnd_pos (snd_ne_zero hN hd hc'), ?_⟩
    · rcases rowNormSnd_eq (rowInv σ p) with h | h <;> rw [h]
      · exact hd
      · simpa using hd
    · rcases rowNormSnd_eq (rowInv σ p) with h | h <;> rw [h]
      · exact hc'
      · simpa using hc'.neg_neg⟩
  invFun q := ⟨rowNormFst (rowMul σ q), by
    obtain ⟨hN', -, hc⟩ := q.2
    have hc' := isCoprime_rowMul σ hc
    have hne : (rowMul σ q).1 ≠ 0 ∨ (rowMul σ q).2 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      rw [h.1, h.2] at hc'
      exact not_isCoprime_zero_zero hc'
    refine ⟨rowNormFst_spec hne, ?_, ?_⟩
    · rcases rowNormFst_eq (rowMul σ q) with h | h <;> rw [h]
      · exact hc'
      · simpa using hc'.neg_neg
    · rcases rowNormFst_eq (rowMul σ q) with h | h <;> rw [h]
      · rw [rowInv_rowMul]; exact hN'
      · rw [rowInv_neg, rowInv_rowMul]; simpa using hN'⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    apply Subtype.ext
    change rowNormFst (rowMul σ (rowNormSnd (rowInv σ p))) = p
    rcases rowNormSnd_eq (rowInv σ p) with h | h <;> rw [h]
    · rw [rowMul_rowInv]; exact rowNormFst_of hp.1
    · rw [rowMul_neg, rowMul_rowInv]; exact rowNormFst_neg_of hp.1
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    apply Subtype.ext
    change rowNormSnd (rowInv σ (rowNormFst (rowMul σ q))) = q
    rcases rowNormFst_eq (rowMul σ q) with h | h <;> rw [h]
    · rw [rowInv_rowMul]; exact rowNormSnd_of_pos hq.2.1
    · rw [rowInv_neg, rowInv_rowMul]; exact rowNormSnd_neg_of_pos hq.2.1

private lemma term_eq (hN : 4 ∣ N) {σ : SL(2, ℤ)} (hσ : 0 < σ 1 0 ∨ σ = 1) (s : ℂ) (z : ℍ)
    (p : rowsPos N σ) :
    (starRingEnd ℂ ((((σ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((σ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ))) ^ (-n) *
      eisTerm n s (σ • z) (rowsEquiv hN σ p) = psiCusp n σ p * seed n s z p := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨hpos, hc, hd⟩ := hp
  have hc' := isCoprime_rowInv σ hc
  have h4 : 4 ∣ (rowInv σ p).1 := by
    have : (4 : ℤ) ∣ N := by exact_mod_cast hN
    exact this.trans hd
  have hJ : ∀ w, pairJ (rowNormSnd (rowInv σ p)).1 (rowNormSnd (rowInv σ p)).2 w =
      pairJ (rowInv σ p).1 (rowInv σ p).2 w := by
    intro w
    rcases rowNormSnd_eq (rowInv σ p) with h | h <;> rw [h]
    simpa using pairJ_neg h4 hc' w
  have hI : ∀ w, imRow (rowNormSnd (rowInv σ p)) w = imRow (rowInv σ p) w := by
    intro w
    rcases rowNormSnd_eq (rowInv σ p) with h | h <;> rw [h]
    simp only [imRow, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [← Complex.normSq_neg]
    congr 2
    ring
  have hp1 : 0 ≤ p.1 := by omega
  change _ * eisTerm n s (σ • z) (rowNormSnd (rowInv σ p)) = _
  unfold eisTerm
  rw [hJ, hI, imRow_rowInv]
  unfold psiCusp seed pairJ
  rw [← sqrt_row hσ hp1 z, map_mul, map_mul, mul_zpow, mul_zpow]
  ring

/-! ### The multiplier on the rows -/

private lemma norm_multJ {a b : ℤ} (h4 : 4 ∣ a) (hab : IsCoprime a b) : ‖multJ a b‖ = 1 := by
  have hg : a.gcd b = 1 := Int.isCoprime_iff_gcd_eq_one.1 hab
  have hk : TauCeti.kroneckerSym a b = 1 ∨ TauCeti.kroneckerSym a b = -1 := by
    rcases TauCeti.kroneckerSym_trichotomy a b with h | h | h
    · exact absurd hg (TauCeti.kroneckerSym_eq_zero_iff.1 h)
    · exact Or.inl h
    · exact Or.inr h
  have hodd : b % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one b with h | h
    · exfalso
      have h2a : (2 : ℤ) ∣ a := (by norm_num : (2 : ℤ) ∣ 4).trans h4
      have h2b : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero h
      have := Int.dvd_gcd h2a h2b
      rw [hg] at this
      norm_num at this
    · exact h
  have he : ‖shimuraEps b‖ = 1 := by
    unfold shimuraEps
    have : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases this with h | h <;> simp [h]
  unfold multJ
  rw [norm_mul, norm_inv, he]
  rcases hk with h | h <;> simp [h]

/-- `(c/d) ε_d⁻¹ = 1` for `(c, d) = (-H s², 1 + H s a)`, `4 ∣ H`. -/
private lemma multJ_delta {H s a : ℤ} (hH : 4 ∣ H) (hH0 : H ≠ 0) :
    multJ (-H * s ^ 2) (1 + H * s * a) = 1 := by
  have hk : TauCeti.kroneckerSym (-H * s ^ 2) (1 + H * s * a) = 1 := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rw [TauCeti.kroneckerSym_mul_left (neg_ne_zero.2 hH0) (pow_ne_zero 2 hs),
      TauCeti.kroneckerSym_sq_one (Int.isCoprime_iff_gcd_eq_one.1
        ⟨-(H * a), 1, by ring⟩), mul_one]
    have h1 : TauCeti.kroneckerSym (-H) (1 + H * s * a) = TauCeti.kroneckerSym (-H) 1 := by
      apply TauCeti.kroneckerSym_mod_right'
      · left
        exact Int.modEq_zero_iff_dvd.2 (dvd_neg.2 hH)
      · rw [show 1 + H * s * a = 1 + (-H) * (-(s * a)) by ring, Int.add_mul_emod_self_left]
    rw [h1, TauCeti.kroneckerSym_one_right]
  have he : shimuraEps (1 + H * s * a) = 1 := by
    obtain ⟨k, rfl⟩ := hH
    unfold shimuraEps
    rw [show 1 + 4 * k * s * a = 1 + 4 * (k * s * a) by ring, Int.add_mul_emod_self_left]
    norm_num
  unfold multJ
  rw [hk, he]
  simp

/-- The multiplier at the rows `(c, d)` and `(c, d + Hc)` agree (`4 ∣ H`): Shimura's cocycle for
`γ δ`, `δ = σ T^H σ⁻¹`, at `z = σ i`. -/
private lemma multJ_shift {σ : SL(2, ℤ)} (hσ : 0 < σ 1 0 ∨ σ = 1) {H c d : ℤ} (hH : 4 ∣ H)
    (hH0 : H ≠ 0) (hc : 0 < c) (h4 : 4 ∣ (rowInv σ (c, d)).1) (hcop : IsCoprime c d) :
    multJ (rowInv σ (c, d + H * c)).1 (rowInv σ (c, d + H * c)).2 =
      multJ (rowInv σ (c, d)).1 (rowInv σ (c, d)).2 := by
  have hdet := sl_det_eq_one σ
  have hσ0 : 0 ≤ σ 1 0 := by
    rcases hσ with h | rfl
    · exact h.le
    · simp
  obtain ⟨u, v, huv⟩ := isCoprime_rowInv σ (p := (c, d)) hcop
  let γ : SL(2, ℤ) := ⟨!![v, -u; (rowInv σ (c, d)).1, (rowInv σ (c, d)).2], by
    rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  let δ : SL(2, ℤ) := σ * ModularGroup.T ^ H * σ⁻¹
  have hδ : δ 1 0 = (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).1 ∧
      δ 1 1 = (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).2 := by
    simp only [δ, rowInv, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    constructor <;> ring
  have hδ' : δ 0 0 = 1 - σ 0 0 * σ 1 0 * H ∧ δ 0 1 = σ 0 0 ^ 2 * H := by
    simp only [δ, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    constructor
    · linear_combination hdet
    · ring
  have hγ10 : γ 1 0 = (rowInv σ (c, d)).1 := rfl
  have hγ11 : γ 1 1 = (rowInv σ (c, d)).2 := rfl
  have hγδ : (γ * δ) 1 0 = (rowInv σ (c, d + H * c)).1 ∧
      (γ * δ) 1 1 = (rowInv σ (c, d + H * c)).2 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, hγ10, hγ11, hδ.1, hδ.2, hδ'.1, hδ'.2]
    simp only [rowInv]
    constructor
    · linear_combination (-(H * c * σ 1 0)) * hdet
    · linear_combination (-(c * σ 0 1) + (d + H * c) * σ 0 0) * hdet
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast h4)
  have hδ4 : δ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, hδ.1]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2
    simp only [rowInv]
    rw [show σ 1 0 * σ 1 1 - (σ 1 0 * H + σ 1 1) * σ 1 0 = H * (-(σ 1 0) ^ 2) by ring]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hH) _
  have hmul := shimuraJ_mul hγ hδ4 (σ • UpperHalfPlane.I)
  have hact : δ • (σ • UpperHalfPlane.I) = σ • ((ModularGroup.T ^ H) • UpperHalfPlane.I) := by
    simp only [δ, mul_smul, inv_smul_smul]
  rw [hact] at hmul
  unfold shimuraJ pairJ at hmul
  rw [hγδ.1, hγδ.2, hδ.1, hδ.2] at hmul
  change _ = multJ (rowInv σ (c, d)).1 (rowInv σ (c, d)).2 * _ * _ at hmul
  rw [hγ10, hγ11] at hmul
  have hw1 : (((ModularGroup.T ^ H) • UpperHalfPlane.I : ℍ) : ℂ) = (UpperHalfPlane.I : ℂ) + H :=
    ModularGroup.coe_T_zpow_smul_eq _
  have A1 := sqrt_row hσ (p := (c, d + H * c)) hc.le UpperHalfPlane.I
  have A2 := sqrt_row hσ (p := (c, d)) hc.le ((ModularGroup.T ^ H) • UpperHalfPlane.I)
  have A3 := sqrt_row hσ (p := (σ 1 0, σ 1 0 * H + σ 1 1)) hσ0 UpperHalfPlane.I
  dsimp only at A1 A2 A3
  rw [hw1] at A2
  have e1 : ((σ 1 0 : ℤ) : ℂ) * ((UpperHalfPlane.I : ℂ) + (H : ℂ)) + ((σ 1 1 : ℤ) : ℂ) =
      ((σ 1 0 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((σ 1 0 * H + σ 1 1 : ℤ) : ℂ) := by
    push_cast; ring
  have e2 : (c : ℂ) * ((UpperHalfPlane.I : ℂ) + (H : ℂ)) + (d : ℂ) =
      (c : ℂ) * (UpperHalfPlane.I : ℂ) + ((d + H * c : ℤ) : ℂ) := by
    push_cast; ring
  rw [e1, e2] at A2
  have hSP : ((c : ℂ) * (UpperHalfPlane.I : ℂ) + ((d + H * c : ℤ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    have := congrArg Complex.im h.1
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, UpperHalfPlane.I_im, UpperHalfPlane.I_re,
      zero_mul, add_zero, mul_one, Complex.zero_im] at this
    have : c = 0 := by exact_mod_cast this
    omega
  have key : multJ (rowInv σ (c, d + H * c)).1 (rowInv σ (c, d + H * c)).2 *
      ((c : ℂ) * (UpperHalfPlane.I : ℂ) + ((d + H * c : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
      multJ (rowInv σ (c, d)).1 (rowInv σ (c, d)).2 *
        multJ (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).1 (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).2 *
      ((c : ℂ) * (UpperHalfPlane.I : ℂ) + ((d + H * c : ℤ) : ℂ)) ^ (1 / 2 : ℂ) := by
    linear_combination
      (-multJ (rowInv σ (c, d + H * c)).1 (rowInv σ (c, d + H * c)).2) * A1 +
      ((σ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + σ 1 1) ^ (1 / 2 : ℂ) * hmul +
      (multJ (rowInv σ (c, d)).1 (rowInv σ (c, d)).2 *
        multJ (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).1 (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).2 *
        (((rowInv σ (c, d)).1 : ℂ) *
          ((σ • ((ModularGroup.T ^ H) • UpperHalfPlane.I) : ℍ) : ℂ) +
            (rowInv σ (c, d)).2) ^ (1 / 2 : ℂ)) * A3 +
      (multJ (rowInv σ (c, d)).1 (rowInv σ (c, d)).2 *
        multJ (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).1
          (rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1)).2) * A2
  have hr : rowInv σ (σ 1 0, σ 1 0 * H + σ 1 1) = (-H * σ 1 0 ^ 2, 1 + H * σ 1 0 * σ 0 0) := by
    ext
    · simp only [rowInv]; ring
    · simp only [rowInv]; linear_combination hdet
  rw [hr, multJ_delta hH hH0, mul_one] at key
  exact mul_right_cancel₀ hSP key

/-! ### Main results -/

/-- The row expansion of `E_σ`. -/
theorem eisCusp_eq_tsum (hN : 4 ∣ N) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1) {s : ℂ} (z : ℍ) :
    eisCusp N n σ s z = ∑' p : rowsPos N σ, psiCusp n σ p * seed n s z p := by
  unfold eisCusp shimuraEis
  rw [← tsum_mul_left, ← (rowsEquiv hN σ).tsum_eq]
  exact tsum_congr fun p => term_eq hN hσ s z p

/-- Periodicity of the rows and of the multiplier in `d'` with period `H c'`. -/
theorem psiCusp_periodic (hN : 4 ∣ N) (hN0 : 0 < N) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1) {c d : ℤ} (hc : 0 < c) (hp : (c, d) ∈ rowsPos N σ) :
    (c, d + (cuspPeriod N : ℤ) * c) ∈ rowsPos N σ ∧
      psiCusp n σ (c, d + (cuspPeriod N : ℤ) * c) = psiCusp n σ (c, d) := by
  obtain ⟨-, hcop, hdiv⟩ := hp
  have hHN : (cuspPeriod N : ℤ) = N * 64 := by
    simp only [cuspPeriod]; push_cast; ring
  have hN4 : (4 : ℤ) ∣ N := by exact_mod_cast hN
  have hH4 : (4 : ℤ) ∣ (cuspPeriod N : ℤ) := by
    rw [hHN]; exact dvd_mul_of_dvd_left hN4 _
  have hH0 : (cuspPeriod N : ℤ) ≠ 0 := by
    rw [hHN]; positivity
  refine ⟨⟨Or.inl hc, hcop.add_mul_right_right _, ?_⟩, ?_⟩
  · change (N : ℤ) ∣ c * σ 1 1 - (d + (cuspPeriod N : ℤ) * c) * σ 1 0
    rw [show c * σ 1 1 - (d + (cuspPeriod N : ℤ) * c) * σ 1 0 =
      (c * σ 1 1 - d * σ 1 0) + N * (-(64 * c * σ 1 0)) by rw [hHN]; ring]
    exact dvd_add hdiv (dvd_mul_right _ _)
  · unfold psiCusp
    rw [multJ_shift hσ hH4 hH0 hc (hN4.trans hdiv) hcop]

/-- `|ψ_σ(p)| = 1` on the rows (used for `|K_σ(ℓ, c)| ≤ c`). -/
theorem norm_psiCusp (hN : 4 ∣ N) {σ : SL(2, ℤ)} {p : ℤ × ℤ} (hp : p ∈ rowsPos N σ) :
    ‖psiCusp n σ p‖ = 1 := by
  obtain ⟨-, hc, hd⟩ := hp
  have hN4 : (4 : ℤ) ∣ N := by exact_mod_cast hN
  unfold psiCusp
  rw [norm_zpow, Complex.norm_conj, norm_multJ (hN4.trans hd) (isCoprime_rowInv σ hc), one_zpow]


end AnalyticRankExpDecay.Shimura

end

end
