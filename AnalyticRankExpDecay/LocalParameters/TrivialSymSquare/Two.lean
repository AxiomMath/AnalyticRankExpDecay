module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Parameter

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.TwoTools
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# A parameter with trivial symmetric square at `p = 2`

We use Dedekind's quaternion field: with `r₂ = √2`, `r₃ = √3`, `A = 2 + r₂`, `B = 3 + r₃`,
`Θ = A B` and `Γ² = Θ` in `ℚ̄₂`, `M = ℚ₂(r₂, r₃, Γ)` is a `Q₈`-extension of `ℚ₂`, totally ramified
(the biquadratic `F = ℚ₂(√2, √3)` is: its square classes `2, 3, 6` avoid `5`). On `W_K`,
`K = ℚ₂(√2)` (the kernel of `ε(g) = g(r₂)/r₂`), `g` rotates the frame `(Γ, Γ', -Γ, -Γ')`,
`Γ' = δ Γ`, `δ = r₂ r₃ / B`, by `k(g) ∈ ℤ/4`, and `θ(g) = i^{k(g)}`. The representation
`ρ = Ind_{W_K}^{W} θ`, with an inertia element `s` (`s r₂ = -r₂`, `s r₃ = r₃`), has determinant
one: `s Γ = ± (r₂/A) Γ` reflects the frame, so `θ ∘ conj_s = θ⁻¹`, and `s² Γ = -Γ`, so
`θ(s²) = -1`. An inertia element `a` with `a r₂ = r₂`, `a r₃ = -r₃` has `θ(a) = ± i`, so `ρ` has
trivial symmetric square. The inertia elements come from the uniformizer `ϖ = (1 + r₃)/r₂ - 1`
of `F`, a root of the Eisenstein polynomial `X⁴ + 4X³ + 2X² - 4X - 2` with `N(ϖ)⁴ = 1/2`.

## Main results

* `thetaC_conj`, `thetaC_inertiaS_sq`: the two relations `θ(s⁻¹ g s) θ(g) = 1` and `θ(s²) = -1`.
* `rho2`: the parameter at `p = 2`.
* `isSqTrivialParameter_rho2`: it has trivial symmetric square.
* `sqTrivialParameter_exists_two`: a parameter with trivial symmetric square at `p = 2`.

## References

* C. J. Bushnell, G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, Berlin, 2006.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.AtTwo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

local notation "𝕃" => AlgebraicClosure ℚ_[2]

local notation "G" => PadicGalois 2

local notation "N" => spectralMulAlgNorm ℚ_[2] (AlgebraicClosure ℚ_[2])

attribute [local instance] galoisActionOnIntegers

/-! ### The elements -/

lemma exists_sqrt (c : 𝕃) : ∃ x : 𝕃, x ^ 2 = c := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `r₂ = √2`. -/
noncomputable def sqrtTwo : 𝕃 := (exists_sqrt 2).choose

lemma sqrtTwo_sq : sqrtTwo ^ 2 = 2 := (exists_sqrt 2).choose_spec

/-- `r₃ = √3`. -/
noncomputable def sqrtThree : 𝕃 := (exists_sqrt 3).choose

lemma sqrtThree_sq : sqrtThree ^ 2 = 3 := (exists_sqrt 3).choose_spec

lemma sqrtTwo_ne_zero : sqrtTwo ≠ 0 := by
  intro h; have := sqrtTwo_sq; rw [h] at this; norm_num at this

lemma sqrtThree_ne_zero : sqrtThree ≠ 0 := by
  intro h; have := sqrtThree_sq; rw [h] at this; norm_num at this

lemma sqrtThree_ne_neg_one : sqrtThree ≠ -1 := by
  intro h; have := sqrtThree_sq; rw [h] at this; norm_num at this

lemma sqrtThree_ne_one : sqrtThree ≠ 1 := by
  intro h; have := sqrtThree_sq; rw [h] at this; norm_num at this

/-- `A = 2 + √2`. -/
noncomputable def twoAddSqrtTwo : 𝕃 := 2 + sqrtTwo

/-- `B = 3 + √3`. -/
noncomputable def threeAddSqrtThree : 𝕃 := 3 + sqrtThree

lemma twoAddSqrtTwo_ne_zero : twoAddSqrtTwo ≠ 0 := by
  intro h
  have h2 : sqrtTwo = -2 := by rw [twoAddSqrtTwo] at h; linear_combination h
  have := sqrtTwo_sq; rw [h2] at this; norm_num at this

lemma twoAddSqrtTwo'_ne_zero : (2 - sqrtTwo : 𝕃) ≠ 0 := by
  intro h
  have h2 : sqrtTwo = 2 := by linear_combination -h
  have := sqrtTwo_sq; rw [h2] at this; norm_num at this

lemma threeAddSqrtThree_ne_zero : threeAddSqrtThree ≠ 0 := by
  intro h
  have h2 : sqrtThree = -3 := by rw [threeAddSqrtThree] at h; linear_combination h
  have := sqrtThree_sq; rw [h2] at this; norm_num at this

lemma threeAddSqrtThree'_ne_zero : (3 - sqrtThree : 𝕃) ≠ 0 := by
  intro h
  have h2 : sqrtThree = 3 := by linear_combination -h
  have := sqrtThree_sq; rw [h2] at this; norm_num at this

/-- `Θ = (2 + √2)(3 + √3)`. -/
noncomputable def ThetaL : 𝕃 := twoAddSqrtTwo * threeAddSqrtThree

lemma ThetaL_ne_zero : ThetaL ≠ 0 := mul_ne_zero twoAddSqrtTwo_ne_zero threeAddSqrtThree_ne_zero

/-- `Γ = √Θ`. -/
noncomputable def gammaL : 𝕃 := (exists_sqrt ThetaL).choose

lemma gammaL_sq : gammaL ^ 2 = ThetaL := (exists_sqrt ThetaL).choose_spec

lemma gammaL_ne_zero : gammaL ≠ 0 := by
  intro h; have := gammaL_sq; rw [h, zero_pow two_ne_zero] at this
  exact ThetaL_ne_zero this.symm

/-- `δ = √2 √3 / (3 + √3)`. -/
noncomputable def deltaL : 𝕃 := sqrtTwo * sqrtThree / threeAddSqrtThree

/-- `Γ' = δ Γ`. -/
noncomputable def gamma'L : 𝕃 := deltaL * gammaL

lemma deltaL_sq : deltaL ^ 2 * threeAddSqrtThree ^ 2 = 6 := by
  rw [deltaL, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ threeAddSqrtThree_ne_zero), mul_pow,
      sqrtTwo_sq, sqrtThree_sq]
  norm_num

lemma deltaL_sq_ne_one : deltaL ^ 2 ≠ 1 := by
  intro h
  have h1 := deltaL_sq
  rw [h, one_mul, threeAddSqrtThree] at h1
  have h2 : sqrtThree = -1 := by linear_combination (h1 - sqrtThree_sq) / 6
  exact sqrtThree_ne_neg_one h2

lemma deltaL_ne_zero : deltaL ≠ 0 := by
  intro h; have := deltaL_sq; rw [h] at this; norm_num at this

lemma deltaL_sq_mul : deltaL ^ 2 * threeAddSqrtThree = 3 - sqrtThree := by
  refine mul_right_cancel₀ threeAddSqrtThree_ne_zero ?_
  rw [mul_assoc, ← sq, deltaL_sq, threeAddSqrtThree]
  linear_combination sqrtThree_sq

lemma gamma'L_sq : gamma'L ^ 2 = twoAddSqrtTwo * (3 - sqrtThree) := by
  rw [gamma'L, mul_pow, gammaL_sq, ThetaL, ← deltaL_sq_mul]; ring

/-- `ε = √2 / (2 + √2)`. -/
noncomputable def epsL : 𝕃 := sqrtTwo / twoAddSqrtTwo

lemma epsL_ne_zero : epsL ≠ 0 := div_ne_zero sqrtTwo_ne_zero twoAddSqrtTwo_ne_zero

lemma epsL_sq_mul : epsL ^ 2 * ThetaL = (2 - sqrtTwo) * threeAddSqrtThree := by
  rw [epsL, ThetaL, div_pow, sqrtTwo_sq, div_mul_eq_mul_div, div_eq_iff
      (pow_ne_zero 2 twoAddSqrtTwo_ne_zero), twoAddSqrtTwo]
  linear_combination ((2 + sqrtTwo) * threeAddSqrtThree) * sqrtTwo_sq

/-! ### Galois action on the square roots -/

lemma galois_sqrtTwo (σ : G) : σ sqrtTwo = sqrtTwo ∨ σ sqrtTwo = -sqrtTwo := by
  apply LocalParameters.sq_eq_sq_cases; rw [← map_pow, sqrtTwo_sq, map_ofNat]

lemma galois_sqrtThree (σ : G) : σ sqrtThree = sqrtThree ∨ σ sqrtThree = -sqrtThree := by
  apply LocalParameters.sq_eq_sq_cases; rw [← map_pow, sqrtThree_sq, map_ofNat]

/-! ### The frame `(Γ, Γ', -Γ, -Γ')` -/

/-- The frame `k ↦ (Γ, Γ', -Γ, -Γ')_k`, `k ∈ ℤ/4`. -/
noncomputable def frame (k : ZMod 4) : 𝕃 := ![gammaL, gamma'L, -gammaL, -gamma'L] k

lemma frame_zero : frame 0 = gammaL := rfl

lemma frame_one : frame 1 = gamma'L := rfl

lemma frame_two : frame 2 = -gammaL := rfl

lemma frame_three : frame 3 = -gamma'L := rfl

lemma frame_add_two (k : ZMod 4) : frame (k + 2) = -frame k := by
  fin_cases k
  · rfl
  · rfl
  · exact (neg_neg gammaL).symm
  · exact (neg_neg gamma'L).symm

lemma gammaL_ne_gamma'L : gammaL ≠ gamma'L := by
  intro h
  have : (deltaL - 1) * gammaL = 0 := by rw [gamma'L] at h; linear_combination -h
  rcases mul_eq_zero.mp this with h' | h'
  · exact deltaL_sq_ne_one (by rw [sub_eq_zero.mp h']; norm_num)
  · exact gammaL_ne_zero h'

lemma gammaL_ne_neg_gamma'L : gammaL ≠ -gamma'L := by
  intro h
  have : (deltaL + 1) * gammaL = 0 := by rw [gamma'L] at h; linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact deltaL_sq_ne_one (by rw [eq_neg_of_add_eq_zero_left h']; norm_num)
  · exact gammaL_ne_zero h'

lemma gamma'_ne_zero : gamma'L ≠ 0 := mul_ne_zero deltaL_ne_zero gammaL_ne_zero

lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k; decide

lemma frame_injective : Function.Injective frame := by
  have h1 := LocalParameters.ne_neg_self gammaL_ne_zero
  have h2 := LocalParameters.ne_neg_self gamma'_ne_zero
  have h3 := gammaL_ne_gamma'L
  have h4 := gammaL_ne_neg_gamma'L
  have h5 : -gammaL ≠ gamma'L := fun h => h4 (by rw [← h, neg_neg])
  have h6 : -gammaL ≠ -gamma'L := fun h => h3 (neg_injective h)
  intro j k h
  rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp only [frame_zero, frame_one, frame_two, frame_three] at h
         first
          | exact h1 h | exact h2 h | exact h3 h | exact h4 h | exact h5 h | exact h6 h
          | exact h1 h.symm | exact h2 h.symm | exact h3 h.symm | exact h4 h.symm
          | exact h5 h.symm | exact h6 h.symm)

/-- `g` rotates the frame by `k`. -/
def Rotates (g : G) (k : ZMod 4) : Prop := ∀ j, g (frame j) = frame (j + k)

lemma rotates_of (g : G) (k : ZMod 4) (h0 : g gammaL = frame k) (h1 : g gamma'L = frame (k + 1)) :
    Rotates g k := by
  intro j
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · rw [zero_add, frame_zero, h0]
  · rw [add_comm, frame_one, h1]
  · rw [frame_two, map_neg, h0, add_comm, frame_add_two]
  · rw [frame_three, map_neg, h1, show (3 : ZMod 4) + k = (k + 1) + 2 by ring, frame_add_two]

lemma exists_rotates {g : G} (hg : g sqrtTwo = sqrtTwo) : ∃ k, Rotates g k := by
  have hA : g twoAddSqrtTwo = twoAddSqrtTwo := by rw [twoAddSqrtTwo, map_add, map_ofNat, hg]
  rcases galois_sqrtThree g with h3 | h3
  · -- `g` fixes `F`
    have hB : g threeAddSqrtThree = threeAddSqrtThree := by
      rw [threeAddSqrtThree, map_add, map_ofNat, h3]
    have hd : g deltaL = deltaL := by rw [deltaL, map_div₀, map_mul, hg, h3, hB]
    have hsq : (g gammaL) ^ 2 = gammaL ^ 2 := by
      rw [← map_pow, gammaL_sq, ThetaL, map_mul, hA, hB]
    rcases LocalParameters.sq_eq_sq_cases hsq with h | h
    · refine ⟨0, rotates_of g 0 (by rw [h, frame_zero]) ?_⟩
      rw [zero_add, frame_one, gamma'L, map_mul, hd, h]
    · refine ⟨2, rotates_of g 2 (by rw [h, frame_two]) ?_⟩
      rw [show (2 : ZMod 4) + 1 = 3 from rfl, frame_three, gamma'L, map_mul, hd, h]; ring
  · -- `g` moves `√3`
    have hB : g threeAddSqrtThree = 3 - sqrtThree := by
      rw [threeAddSqrtThree, map_add, map_ofNat, h3]; ring
    have hd : g deltaL * deltaL = -1 := by
      rw [deltaL, map_div₀, map_mul, hg, h3, hB, threeAddSqrtThree, div_mul_div_comm,
        div_eq_iff
            (mul_ne_zero threeAddSqrtThree'_ne_zero
            (by rw [← threeAddSqrtThree]; exact threeAddSqrtThree_ne_zero))]
      linear_combination (-sqrtThree ^ 2) * sqrtTwo_sq - 3 * sqrtThree_sq
    have hsq : (g gammaL) ^ 2 = gamma'L ^ 2 := by
      rw [← map_pow, gammaL_sq, ThetaL, map_mul, hA, hB, gamma'L_sq]
    have hg' : ∀ z : 𝕃, g gammaL = z * gamma'L → g gamma'L = -z * gammaL := by
      intro z hz
      rw [gamma'L, map_mul, hz, gamma'L]
      linear_combination (z * gammaL) * hd
    rcases LocalParameters.sq_eq_sq_cases hsq with h | h
    · refine ⟨1, rotates_of g 1 (by rw [h, frame_one]) ?_⟩
      rw [show (1 : ZMod 4) + 1 = 2 from rfl, frame_two, hg' 1 (by rw [h, one_mul])]; ring
    · refine ⟨3, rotates_of g 3 (by rw [h, frame_three]) ?_⟩
      rw [show (3 : ZMod 4) + 1 = 0 from rfl, frame_zero, hg' (-1) (by rw [h]; ring)]; ring

open Classical in
/-- The rotation `k(g)` of the frame by `g` (meaningful when `g` fixes `√2`). -/
noncomputable def rotation (g : G) : ZMod 4 := if h : ∃ k, Rotates g k then h.choose else 0

lemma rotates_rotation {g : G} (hg : g sqrtTwo = sqrtTwo) : Rotates g (rotation g) := by
  have h := exists_rotates hg
  rw [rotation, dite_eq_left h]; exact h.choose_spec

lemma apply_gamma {g : G} (hg : g sqrtTwo = sqrtTwo) : g gammaL = frame (rotation g) := by
  have := rotates_rotation hg 0
  rwa [frame_zero, zero_add] at this

lemma rotation_eq {g : G} (hg : g sqrtTwo = sqrtTwo) {k : ZMod 4} (hk : g gammaL = frame k) :
    rotation g = k :=
  frame_injective ((apply_gamma hg).symm.trans hk)

lemma rotation_mul {g h : G} (hg : g sqrtTwo = sqrtTwo) (hh : h sqrtTwo = sqrtTwo) : rotation
    (g * h) = rotation g + rotation h := by
  have hgh : (g * h) sqrtTwo = sqrtTwo := by rw [AlgEquiv.mul_apply, hh, hg]
  refine rotation_eq hgh ?_
  rw [AlgEquiv.mul_apply, apply_gamma hh, rotates_rotation hg, add_comm]

lemma rotation_one : rotation (1 : G) = 0 :=
    rotation_eq (AlgEquiv.one_apply _) (by rw [AlgEquiv.one_apply]; rfl)

/-! ### The character `θ` -/

/-- `χ(k) = i^k` on `ℤ/4`. -/
noncomputable def chi4 (k : ZMod 4) : ℂ := Complex.I ^ k.val

lemma I_pow_mod (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma chi4_add (a b : ZMod 4) : chi4 (a + b) = chi4 a * chi4 b := by
  rw [chi4, chi4, chi4, ZMod.val_add, I_pow_mod, pow_add]

lemma chi4_zero : chi4 0 = 1 := rfl

lemma chi4_two : chi4 2 = -1 := by
  rw [chi4, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

lemma chi4_neg_mul (k : ZMod 4) : chi4 (-k) * chi4 k = 1 := by
  rw [← chi4_add, neg_add_cancel, chi4_zero]

lemma chi4_mem (k : ZMod 4) : chi4 k ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · simp [chi4_zero]
  · simp [chi4, show (1 : ZMod 4).val = 1 from rfl]
  · simp [chi4_two]
  · simp [chi4, show (3 : ZMod 4).val = 3 from rfl, pow_succ]

open Classical in
/-- `ε(σ) = σ(√2)/√2 ∈ {±1}`. -/
noncomputable def r2Sign : G →* ℤˣ where
  toFun σ := if σ sqrtTwo = sqrtTwo then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne := LocalParameters.ne_neg_self sqrtTwo_ne_zero
    rcases galois_sqrtTwo σ with h1 | h1 <;> rcases galois_sqrtTwo τ with h2 | h2 <;>
      simp [AlgEquiv.mul_apply, h1, h2, map_neg, hne.symm]

lemma r2Sign_eq_one_iff (σ : G) : r2Sign σ = 1 ↔ σ sqrtTwo = sqrtTwo := by
  simp only [r2Sign, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; decide

lemma r2Sign_eq_neg_one_of {σ : G} (h : σ sqrtTwo = -sqrtTwo) : r2Sign σ = -1 := by
  have hne : σ sqrtTwo ≠ sqrtTwo :=
      fun h' => LocalParameters.ne_neg_self sqrtTwo_ne_zero (h'.symm.trans h)
  simp [r2Sign, hne]

/-- The sign on the Weil group; its kernel is `W_K`, `K = ℚ₂(√2)`. -/
noncomputable abbrev weilSign : weilGroup 2 →* ℤˣ := r2Sign.comp (weilGroup 2).subtype

lemma weilSign_eq_one_iff (g : weilGroup 2) : weilSign g = 1 ↔ (g : G) sqrtTwo = sqrtTwo :=
    r2Sign_eq_one_iff _

/-- `θ(g) = i^{k(g)}` on `W_K`. -/
noncomputable def thetaC (g : weilGroup 2) : ℂ := chi4 (rotation (g : G))

lemma thetaC_mul (g h : weilGroup 2) (hg : weilSign g = 1) (hh : weilSign h = 1) :
    thetaC (g * h) = thetaC g * thetaC h := by
  rw [thetaC, thetaC, thetaC, Subgroup.coe_mul,
    rotation_mul ((weilSign_eq_one_iff g).mp hg) ((weilSign_eq_one_iff h).mp hh), chi4_add]

lemma thetaC_one : thetaC 1 = 1 := by
  rw [thetaC, OneMemClass.coe_one, rotation_one, chi4_zero]

/-! ### The uniformizer `ϖ` of `ℚ₂(√2, √3)` and the inertia elements -/

/-- `ϖ = (1 + √3)/√2 - 1`. -/
noncomputable def varpiL : 𝕃 := (1 + sqrtThree) / sqrtTwo - 1

lemma varpiL_add_one : varpiL + 1 = (1 + sqrtThree) / sqrtTwo := by rw [varpiL]; ring

lemma varpiL_add_one_sq : (varpiL + 1) ^ 2 = 2 + sqrtThree := by
  rw [varpiL_add_one, div_pow, sqrtTwo_sq, div_eq_iff two_ne_zero]; linear_combination sqrtThree_sq

/-- `X⁴ + 4X³ + 2X² - 4X - 2`, Eisenstein at `2`. -/
noncomputable def eisensteinPoly : ℤ_[2][X] := X ^ 4 + C 4 * X ^ 3 + C 2 * X ^ 2 - C 4 * X - C 2

lemma aeval_eisensteinPoly (y : 𝕃) : aeval y eisensteinPoly = y ^ 4 + 4 * y ^ 3 + 2 * y ^ 2 - 4 *
    y - 2 := by
  have h4 : algebraMap ℤ_[2] 𝕃 4 = 4 := by
    rw [show (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) by norm_num, map_natCast]; norm_num
  have h2 : algebraMap ℤ_[2] 𝕃 2 = 2 := by
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, map_natCast]; norm_num
  simp only [eisensteinPoly, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, h4, h2]

lemma aeval_eisensteinPoly_of {y t : 𝕃} (ht : t ^ 2 = 3) (hy : (y + 1) ^ 2 = 2 + t) : aeval y
    eisensteinPoly = 0 := by
  rw [aeval_eisensteinPoly]; linear_combination ((y + 1) ^ 2 - 2 + t) * hy + ht

lemma eisensteinPoly_monic : eisensteinPoly.Monic := by unfold eisensteinPoly; monicity!

lemma eisensteinPoly_natDegree : eisensteinPoly.natDegree = 4 := by
  unfold eisensteinPoly; compute_degree!

lemma two_mem_maximalIdeal : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span (by simp)

lemma four_mem_maximalIdeal : (4 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [show (4 : ℤ_[2]) = 2 * 2 by norm_num]; exact Ideal.mul_mem_left _ _ two_mem_maximalIdeal

lemma eisensteinPoly_isEisensteinAt : eisensteinPoly.IsEisensteinAt
    (IsLocalRing.maximalIdeal ℤ_[2]) := by
  refine ⟨?_, fun {n} hn => ?_, ?_⟩
  · rw [eisensteinPoly_monic.leadingCoeff]
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top
      ((Ideal.eq_top_iff_one _).mpr h)
  · rw [eisensteinPoly_natDegree] at hn
    interval_cases n <;>
      simp [eisensteinPoly, coeff_X, coeff_C, coeff_X_pow, -IsLocalRing.mem_maximalIdeal,
          two_mem_maximalIdeal,
        four_mem_maximalIdeal]
  · have h0 : eisensteinPoly.coeff 0 = -2 := by simp [eisensteinPoly, coeff_X, coeff_C, coeff_X_pow]
    rw [h0, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_neg]
    have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2); exact_mod_cast this
    rw [h2]
    norm_num

/-- `eisensteinPoly` over `ℚ₂`. -/
noncomputable def eisensteinPolyQ : ℚ_[2][X] := eisensteinPoly.map (algebraMap ℤ_[2] ℚ_[2])

lemma eisensteinPolyQ_monic : eisensteinPolyQ.Monic := eisensteinPoly_monic.map _

lemma eisensteinPolyQ_natDegree : eisensteinPolyQ.natDegree = 4 := by
  rw [eisensteinPolyQ, eisensteinPoly_monic.natDegree_map, eisensteinPoly_natDegree]

lemma eisensteinPolyQ_irreducible : Irreducible eisensteinPolyQ :=
  irreducible_map_of_isEisensteinAt eisensteinPoly eisensteinPoly_monic
      eisensteinPoly_isEisensteinAt (by rw [eisensteinPoly_natDegree]; norm_num)

lemma aeval_eisensteinPolyQ (y : 𝕃) : aeval y eisensteinPolyQ = aeval y eisensteinPoly :=
    aeval_map_algebraMap ℚ_[2] y eisensteinPoly

lemma isIntegral_varpiL : IsIntegral ℤ_[2] varpiL :=
  ⟨eisensteinPoly, eisensteinPoly_monic, by rw [← aeval_def]; exact aeval_eisensteinPoly_of
                                             sqrtThree_sq varpiL_add_one_sq⟩

/-- `ϖ` as an integer. -/
noncomputable def varpiO : PadicIntegers 2 := ⟨varpiL, isIntegral_varpiL⟩

lemma spectralMulAlgNorm_two : N (2 : 𝕃) = 2⁻¹ := by
  rw [← map_ofNat (algebraMap ℚ_[2] 𝕃) 2, spectralMulAlgNorm_algebraMap]
  have := Padic.norm_p (p := 2); exact_mod_cast this

lemma spectralMulAlgNorm_one_add_sqrtThree : N (1 + sqrtThree) ^ 2 = 2⁻¹ := by
  refine spectralMulAlgNorm_sq_of_mul_add (d := -2) ?_ ?_
  · rw [show (1 + sqrtThree) * (1 + sqrtThree + -2) = 2 by linear_combination sqrtThree_sq,
                                                            spectralMulAlgNorm_two]
  · rw [spectralMulAlgNorm_neg, spectralMulAlgNorm_two]; norm_num

lemma spectralMulAlgNorm_varpiL_sq : N varpiL ^ 2 = N (1 + sqrtThree) := by
  refine spectralMulAlgNorm_sq_of_mul_add (d := 2) ?_ ?_
  · rw [show varpiL * (varpiL + 2) = 1 + sqrtThree by linear_combination varpiL_add_one_sq]
  · have h := spectralMulAlgNorm_one_add_sqrtThree
    have h0 := apply_nonneg N (1 + sqrtThree)
    rw [spectralMulAlgNorm_two]
    nlinarith

lemma spectralMulAlgNorm_varpiL : N (varpiO : 𝕃) ^ 4 = ((2 : ℕ) : ℝ)⁻¹ := by
  change N varpiL ^ 4 = _
  rw [show 4 = 2 * 2 from rfl, pow_mul, spectralMulAlgNorm_varpiL_sq,
      spectralMulAlgNorm_one_add_sqrtThree]; norm_num

lemma exists_inertia_varpi {y : 𝕃} (hy : aeval y eisensteinPoly = 0) :
    ∃ σ : G, IsPadicInertia σ ∧ σ varpiL = y :=
  exists_inertia_of_poly (by norm_num : 0 < 4) varpiO eisensteinPolyQ eisensteinPolyQ_monic
                              eisensteinPolyQ_natDegree eisensteinPolyQ_irreducible
    (by rw [aeval_eisensteinPolyQ]; exact aeval_eisensteinPoly_of sqrtThree_sq varpiL_add_one_sq)
         spectralMulAlgNorm_varpiL
    (by rw [aeval_eisensteinPolyQ]; exact hy)

lemma one_add_sqrtThree_ne_zero : (1 + sqrtThree : 𝕃) ≠ 0 := by
  intro h; exact sqrtThree_ne_neg_one (by linear_combination h)

lemma one_sub_sqrtThree_ne_zero : (1 - sqrtThree : 𝕃) ≠ 0 := by
  intro h; exact sqrtThree_ne_one (by linear_combination -h)

lemma galois_sqrtThree_varpi (σ : G) : σ sqrtThree = (σ varpiL + 1) ^ 2 - 2 := by
  have h : sqrtThree = (varpiL + 1) ^ 2 - 2 := by rw [varpiL_add_one_sq]; ring
  conv_lhs => rw [h]
  rw [map_sub, map_pow, map_add, map_one, map_ofNat]

lemma galois_sqrtTwo_varpi (σ : G) : σ sqrtTwo = (1 + σ sqrtThree) / (σ varpiL + 1) := by
  have h : sqrtTwo = (1 + sqrtThree) / (varpiL + 1) := by
    rw [varpiL_add_one]; field_simp [one_add_sqrtThree_ne_zero, sqrtTwo_ne_zero]
  conv_lhs => rw [h]
  rw [map_div₀, map_add, map_add, map_one]

lemma exists_s : ∃ σ : G, IsPadicInertia σ ∧ σ sqrtTwo = -sqrtTwo ∧ σ sqrtThree = sqrtThree := by
  have hy : ((1 + sqrtThree) / -sqrtTwo - 1 + 1) ^ 2 = 2 + sqrtThree := by
    rw [sub_add_cancel, div_pow, neg_sq, sqrtTwo_sq, div_eq_iff two_ne_zero]
    linear_combination sqrtThree_sq
  obtain ⟨σ, hσ, hσy⟩ := exists_inertia_varpi (aeval_eisensteinPoly_of sqrtThree_sq hy)
  have h3 : σ sqrtThree = sqrtThree := by rw [galois_sqrtThree_varpi, hσy, hy]; ring
  refine ⟨σ, hσ, ?_, h3⟩
  rw [galois_sqrtTwo_varpi, h3, hσy, sub_add_cancel]
  field_simp [one_add_sqrtThree_ne_zero, sqrtTwo_ne_zero]

lemma exists_a : ∃ σ : G, IsPadicInertia σ ∧ σ sqrtTwo = sqrtTwo ∧ σ sqrtThree = -sqrtThree := by
  have hy : ((1 - sqrtThree) / sqrtTwo - 1 + 1) ^ 2 = 2 + -sqrtThree := by
    rw [sub_add_cancel, div_pow, sqrtTwo_sq, div_eq_iff two_ne_zero]
    linear_combination sqrtThree_sq
  obtain ⟨σ, hσ, hσy⟩ := exists_inertia_varpi
    (aeval_eisensteinPoly_of (by rw [neg_sq]; exact sqrtThree_sq) hy)
  have h3 : σ sqrtThree = -sqrtThree := by rw [galois_sqrtThree_varpi, hσy, hy]; ring
  refine ⟨σ, hσ, ?_, h3⟩
  rw [galois_sqrtTwo_varpi, h3, hσy, sub_add_cancel, ← sub_eq_add_neg]
  field_simp [one_sub_sqrtThree_ne_zero, sqrtTwo_ne_zero]

lemma inertia_mem_weil {σ : G} (h : IsPadicInertia σ) : σ ∈ weilGroup 2 :=
  ⟨0, 0, (isPadicInertia_iff_frobeniusRelation σ).mp h⟩

/-- The inertia element `s`: `s √2 = -√2`, `s √3 = √3`. -/
noncomputable def inertiaS : weilGroup 2 :=
    ⟨exists_s.choose, inertia_mem_weil exists_s.choose_spec.1⟩

/-- The inertia element `a`: `a √2 = √2`, `a √3 = -√3`. -/
noncomputable def inertiaA : weilGroup 2 :=
    ⟨exists_a.choose, inertia_mem_weil exists_a.choose_spec.1⟩

lemma inertiaS_inertia : IsPadicInertia (inertiaS : G) := exists_s.choose_spec.1

lemma inertiaA_inertia : IsPadicInertia (inertiaA : G) := exists_a.choose_spec.1

lemma inertiaS_sqrtTwo : (inertiaS : G) sqrtTwo = -sqrtTwo := exists_s.choose_spec.2.1

lemma inertiaS_sqrtThree : (inertiaS : G) sqrtThree = sqrtThree := exists_s.choose_spec.2.2

lemma inertiaA_sqrtTwo : (inertiaA : G) sqrtTwo = sqrtTwo := exists_a.choose_spec.2.1

lemma inertiaA_sqrtThree : (inertiaA : G) sqrtThree = -sqrtThree := exists_a.choose_spec.2.2

lemma inertiaS_weilSign : weilSign inertiaS = -1 := r2Sign_eq_neg_one_of inertiaS_sqrtTwo

lemma inertiaA_weilSign : weilSign inertiaA = 1 :=
    (weilSign_eq_one_iff inertiaA).mpr inertiaA_sqrtTwo

/-! ### `s` reflects the frame -/

lemma inertiaS_reflects : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧
    ∀ j, (inertiaS : G) (frame j) = u * epsL * frame (-j) := by
  have hA : (inertiaS : G) twoAddSqrtTwo = 2 - sqrtTwo := by
    rw [twoAddSqrtTwo, map_add, map_ofNat, inertiaS_sqrtTwo]; ring
  have hB : (inertiaS : G) threeAddSqrtThree = threeAddSqrtThree := by
    rw [threeAddSqrtThree, map_add, map_ofNat, inertiaS_sqrtThree]
  have hd : (inertiaS : G) deltaL = -deltaL := by
    rw [deltaL, map_div₀, map_mul, inertiaS_sqrtTwo, inertiaS_sqrtThree, hB]; ring
  have hsq : ((inertiaS : G) gammaL) ^ 2 = (epsL * gammaL) ^ 2 := by
    rw [← map_pow, gammaL_sq, ThetaL, map_mul, hA, hB, mul_pow, gammaL_sq, epsL_sq_mul]
  obtain ⟨u, hu, hsu⟩ : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧ (inertiaS : G) gammaL = u * epsL * gammaL := by
    rcases LocalParameters.sq_eq_sq_cases hsq with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hs' : (inertiaS : G) gamma'L = -(u * epsL * gamma'L) := by
    rw [gamma'L, map_mul, hd, hsu]; ring
  refine ⟨u, hu, fun j => ?_⟩
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · rw [neg_zero, frame_zero, hsu]
  · rw [show -(1 : ZMod 4) = 3 from rfl, frame_one, frame_three, hs']; ring
  · rw [show -(2 : ZMod 4) = 2 from rfl, frame_two, map_neg, hsu]; ring
  · rw [show -(3 : ZMod 4) = 1 from rfl, frame_three, frame_one, map_neg, hs']; ring

lemma sWinv_sqrtTwo : (inertiaS : G)⁻¹ sqrtTwo = -sqrtTwo := by
  apply LocalParameters.inv_apply_eq; rw [map_neg, inertiaS_sqrtTwo, neg_neg]

lemma coe_conj (g : weilGroup 2) : ((inertiaS⁻¹ * g * inertiaS : weilGroup 2) : G) =
    (inertiaS : G)⁻¹ * g * inertiaS :=
  rfl

lemma conj_sqrtTwo (g : weilGroup 2) (hg : (g : G) sqrtTwo = sqrtTwo) :
    ((inertiaS⁻¹ * g * inertiaS : weilGroup 2) : G) sqrtTwo = sqrtTwo := by
  rw [coe_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, inertiaS_sqrtTwo, map_neg, hg, map_neg,
      sWinv_sqrtTwo,
    neg_neg]

lemma rotation_conj (g : weilGroup 2) (hg : (g : G) sqrtTwo = sqrtTwo) :
    rotation ((inertiaS⁻¹ * g * inertiaS : weilGroup 2) : G) = -rotation (g : G) := by
  obtain ⟨u, hu, hs⟩ := inertiaS_reflects
  set h : G := ((inertiaS⁻¹ * g * inertiaS : weilGroup 2) : G)
  have hh : h sqrtTwo = sqrtTwo := conj_sqrtTwo g hg
  have hsh : (inertiaS : G) * h = (g : G) * inertiaS := by
    simp only [h, coe_conj]; group
  have he : (g : G) epsL = epsL := by rw [epsL, map_div₀, twoAddSqrtTwo, map_add, map_ofNat, hg]
  have key := congrArg (fun σ : G => σ gammaL) hsh
  simp only [AlgEquiv.mul_apply] at key
  rw [apply_gamma hh, hs, ← frame_zero, hs, neg_zero, map_mul, map_mul, LocalParameters.map_sign hu,
    he, frame_zero, apply_gamma hg] at key
  have hue : u * epsL ≠ 0 := mul_ne_zero (by rcases hu with rfl | rfl <;> norm_num) epsL_ne_zero
  have := frame_injective (mul_left_cancel₀ hue key)
  rw [← this, neg_neg]

/-- **Anti-invariance**: `θ(s⁻¹ g s) θ(g) = 1` on `W_K`. -/
lemma thetaC_conj (g : weilGroup 2) (hg : weilSign g = 1) :
    thetaC (inertiaS⁻¹ * g * inertiaS) * thetaC g = 1 := by
  rw [thetaC, thetaC, rotation_conj g ((weilSign_eq_one_iff g).mp hg), chi4_neg_mul]

lemma weilSign_inertiaS_sq : weilSign (inertiaS * inertiaS) = 1 := by
  rw [map_mul, inertiaS_weilSign]; rfl

/-- `θ(s²) = -1`. -/
lemma thetaC_inertiaS_sq : thetaC (inertiaS * inertiaS) = -1 := by
  obtain ⟨u, hu, hs⟩ := inertiaS_reflects
  have h2 : ((inertiaS * inertiaS : weilGroup 2) : G) sqrtTwo = sqrtTwo :=
      (weilSign_eq_one_iff _).mp weilSign_inertiaS_sq
  have hse : (inertiaS : G) epsL * epsL = -1 := by
    rw [epsL, map_div₀, twoAddSqrtTwo, map_add, map_ofNat, inertiaS_sqrtTwo, div_mul_div_comm,
      div_eq_iff (mul_ne_zero (by rw [← sub_eq_add_neg]; exact twoAddSqrtTwo'_ne_zero)
        (by rw [← twoAddSqrtTwo]; exact twoAddSqrtTwo_ne_zero))]
    linear_combination (-2 : 𝕃) * sqrtTwo_sq
  have hu2 : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hg : ((inertiaS * inertiaS : weilGroup 2) : G) gammaL = frame 2 := by
    change (inertiaS : G) ((inertiaS : G) gammaL) = frame 2
    rw [← frame_zero, hs, neg_zero, map_mul, map_mul, LocalParameters.map_sign hu, hs, neg_zero,
      frame_zero, frame_two]
    linear_combination (u * u * gammaL) * hse - gammaL * hu2
  rw [thetaC, rotation_eq h2 hg, chi4_two]

lemma thetaC_inertiaA_sq : (thetaC inertiaA) ^ 2 ≠ 1 := by
  have hA : (inertiaA : G) twoAddSqrtTwo = twoAddSqrtTwo := by
    rw [twoAddSqrtTwo, map_add, map_ofNat, inertiaA_sqrtTwo]
  have hB : (inertiaA : G) threeAddSqrtThree = 3 - sqrtThree := by
    rw [threeAddSqrtThree, map_add, map_ofNat, inertiaA_sqrtThree]; ring
  have hsq : ((inertiaA : G) gammaL) ^ 2 = twoAddSqrtTwo * (3 - sqrtThree) := by
    rw [← map_pow, gammaL_sq, ThetaL, map_mul, hA, hB]
  have hga := apply_gamma inertiaA_sqrtTwo
  have hne : twoAddSqrtTwo * (3 - sqrtThree) ≠ gammaL ^ 2 := by
    rw [gammaL_sq, ThetaL, threeAddSqrtThree]
    intro h
    have : twoAddSqrtTwo * (2 * sqrtThree) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact twoAddSqrtTwo_ne_zero h'
    · exact sqrtThree_ne_zero ((mul_eq_zero.mp h').resolve_left two_ne_zero)
  rw [thetaC]
  rcases zmod4_cases (rotation (inertiaA : G)) with h | h | h | h <;> rw [h] at hga ⊢
  · exact absurd (by rw [← hsq, hga, frame_zero] : twoAddSqrtTwo * (3 - sqrtThree) = gammaL ^ 2) hne
  · rw [chi4, show (1 : ZMod 4).val = 1 from rfl, pow_one, Complex.I_sq]; norm_num
  · exact absurd
      (by rw [← hsq, hga, frame_two, neg_sq] : twoAddSqrtTwo * (3 - sqrtThree) = gammaL ^ 2) hne
  · rw [chi4, show (3 : ZMod 4).val = 3 from rfl, ← pow_mul, show 3 * 2 = 4 + 2 from rfl,
      pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]; norm_num

/-! ### The parameter -/

lemma thetaC_mem (g : weilGroup 2) :
    thetaC g ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := chi4_mem _

lemma indEntry_mem (g : weilGroup 2) :
    indEntry weilSign thetaC g ∈ insert 0 ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  unfold indEntry; split_ifs
  · exact Set.mem_insert_of_mem _ (thetaC_mem g)
  · exact Set.mem_insert _ _

/-- `ρ = Ind θ` as a homomorphism to the matrices. -/
noncomputable def rhoMat : weilGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  indMatHom (ε := weilSign) (s := inertiaS) (f := thetaC) inertiaS_weilSign thetaC_one
    (fun g h hg hh => thetaC_mul g h hg hh)

/-- `ρ = Ind θ`. -/
noncomputable def rhoW : weilGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) ℂ := rhoMat.toHomUnits

lemma rhoW_val (w : weilGroup 2) :
    ((rhoW w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      indMat weilSign inertiaS thetaC w := rfl

lemma rhoW_range_finite : (Set.range rhoW).Finite := by
  refine ((finite_matrices_of_entries
    (Set.Finite.insert 0 (Set.toFinite ({1, Complex.I, -1, -Complex.I} : Set ℂ)))).preimage
    (Function.Injective.injOn (fun a b h => Units.ext h))).subset ?_
  rintro _ ⟨w, rfl⟩
  change ∀ i j, (indMat weilSign inertiaS thetaC w) i j ∈ insert 0
      ({1, Complex.I, -1, -Complex.I} : Set ℂ)
  intro i j
  rw [indMat]
  fin_cases i <;> fin_cases j <;> exact indEntry_mem _

/-- The stabilizer of an element, as an open subgroup. -/
noncomputable def stabOpen (x : 𝕃) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G x, stabilizer_isOpen_of_isIntegral (K := ℚ_[2]) _⟩

/-- The open subgroup fixing `Γ` and `√2`. -/
noncomputable def stabSubgroup : OpenSubgroup G := stabOpen gammaL ⊓ stabOpen sqrtTwo

lemma weilSign_conj (g : weilGroup 2) : weilSign (inertiaS⁻¹ * g * inertiaS) = weilSign g := by
  simp only [map_mul, map_inv, inertiaS_weilSign]; rw [mul_comm, ← mul_assoc]; simp

lemma rhoW_trivial (w : weilGroup 2) (hU : (w : G) ∈ stabSubgroup) :
    rhoW w = 1 := by
  obtain ⟨hgam, hr2⟩ := hU
  have hgam' : (w : G) gammaL = gammaL := hgam
  have hr2' : (w : G) sqrtTwo = sqrtTwo := hr2
  have he : weilSign w = 1 := (weilSign_eq_one_iff w).mpr hr2'
  have ht : thetaC w = 1 := by rw [thetaC, rotation_eq hr2' (by rw [hgam', frame_zero]), chi4_zero]
  have ht' : thetaC (inertiaS⁻¹ * w * inertiaS) = 1 := by
    have := thetaC_conj w he; rwa [ht, mul_one] at this
  have h1 : weilSign (w * inertiaS) = -1 := by rw [map_mul, he, inertiaS_weilSign, one_mul]
  have h2 : weilSign (inertiaS⁻¹ * w) = -1 := by
    rw [map_mul, map_inv, he, inertiaS_weilSign, mul_one]; rfl
  have h3 : weilSign (inertiaS⁻¹ * w * inertiaS) = 1 := by rw [weilSign_conj, he]
  apply Units.ext
  rw [rhoW_val, Units.val_one, indMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [indEntry, he, h1, h2, h3, ht, ht']

/-- The parameter at `p = 2`. -/
noncomputable def rho2 : PadicLocalParameter 2 2 :=
  PadicLocalParameter.ofFinite rhoW rhoW_range_finite stabSubgroup fun w _ => rhoW_trivial w

/-- **A parameter with trivial symmetric square at `p = 2`.** -/
theorem isSqTrivialParameter_rho2 : IsSqTrivialParameter rho2 := by
  have hdet : ∀ w : weilGroup 2, Matrix.det (((rho2.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun w =>
    indMat_det inertiaS_weilSign thetaC_one (fun g h hg hh => thetaC_mul g h hg hh) thetaC_conj
      thetaC_inertiaS_sq w
  have ha := thetaC_conj inertiaA inertiaA_weilSign
  refine isSqTrivialParameter_of_inertia rho2 hdet inertiaA inertiaS inertiaA_inertia
      inertiaS_inertia (thetaC inertiaA) (-1)
    thetaC_inertiaA_sq (by norm_num) ?_ ?_
  · change indMat weilSign inertiaS thetaC inertiaA = _
    have h1 : weilSign (inertiaA * inertiaS) = -1 := by
      rw [map_mul, inertiaA_weilSign, inertiaS_weilSign, one_mul]
    have h2 : weilSign (inertiaS⁻¹ * inertiaA) = -1 := by
      rw [map_mul, map_inv, inertiaA_weilSign, inertiaS_weilSign, mul_one]; rfl
    have h3 : weilSign (inertiaS⁻¹ * inertiaA * inertiaS) = 1 := by
      rw [weilSign_conj, inertiaA_weilSign]
    have h4 : thetaC (inertiaS⁻¹ * inertiaA * inertiaS) = (thetaC inertiaA)⁻¹ :=
        eq_inv_of_mul_eq_one_left ha
    rw [indMat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [indEntry, inertiaA_weilSign, h1, h2, h3, h4]
  · change indMat weilSign inertiaS thetaC inertiaS = _
    have h1 : weilSign (inertiaS⁻¹ * inertiaS) = 1 := by rw [inv_mul_cancel, map_one]
    have h2 : weilSign (inertiaS⁻¹ * inertiaS * inertiaS) = -1 := by
      rw [inv_mul_cancel, one_mul, inertiaS_weilSign]
    rw [indMat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [indEntry, inertiaS_weilSign, weilSign_inertiaS_sq, thetaC_inertiaS_sq, thetaC_one]

/-- **Existence at `p = 2`** of a parameter with trivial symmetric square. -/
theorem sqTrivialParameter_exists_two :
    ∃ ρ : PadicLocalParameter 2 2, IsSqTrivialParameter ρ := ⟨rho2, isSqTrivialParameter_rho2⟩


end AnalyticRankExpDecay.LocalParameters.AtTwo

end
