module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Parameter
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# A parameter with trivial symmetric square at `p = 3`

With `π⁶ = -3` in `ℚ̄₃`, `d = π³ = √-3`, `β = -π²` (`β³ = 3`), `ζ = (-1 + d)/2`, `γ² = d` and
`i² = -1`, let `K = ℚ₃(d)` and on `W_K` (the kernel of the sign `ε(g) = g(d)/d`)
`θ(g) = θ₃(g) ψ(g) χ(g)` with `θ₃(g) = ι(gβ/β) ∈ μ₃`, `ψ(g) = gγ/γ ∈ {±1}`, `χ(g) = i^{deg g}`.
Then `ρ = Ind_{W_K}^{W} θ`, with an inertia element `s` (`s π = -π`), has determinant one
(`θ ∘ conj_s = θ⁻¹`, `θ(s²) = -1`), and inertia contains `a` (`a π = ζ π`) with
`ρ(a) = diag(±ω², ±ω)` and `s` with `ρ(s) = [[0, -1], [1, 0]]`, so `ρ` has trivial symmetric
square by `isSqTrivialParameter_of_inertia`.

## Main results

* `thetaC_conj`, `thetaC_inertiaS_sq`: the two relations `θ(s⁻¹ g s) θ(g) = 1` and `θ(s²) = -1`.
* `rho3`: the parameter at `p = 3`.
* `isSqTrivialParameter_rho3`: it has trivial symmetric square.
* `sqTrivialParameter_exists_three`: a parameter with trivial symmetric square at `p = 3`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.AtThree

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

local notation "𝕃" => AlgebraicClosure ℚ_[3]

local notation "G" => PadicGalois 3

attribute [local instance] galoisActionOnIntegers

/-! ### The elements -/

lemma exists_pi : ∃ x : 𝕃, x ^ 6 = algebraMap ℚ_[3] 𝕃 (-3) :=
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `π`, a root of `X⁶ + 3`. -/
noncomputable def uniformizer : 𝕃 := exists_pi.choose

lemma uniformizer_pow_six : uniformizer ^ 6 = algebraMap ℚ_[3] 𝕃 (-3) := exists_pi.choose_spec

lemma uniformizer_pow_six_eq_neg_three : uniformizer ^ 6 = -3 := by
  rw [uniformizer_pow_six, map_neg, map_ofNat]

lemma isIntegral_uniformizer : IsIntegral ℤ_[3] uniformizer :=
  ⟨X ^ 6 + C 3, by
    have := monic_X_pow_add_C (3 : ℤ_[3]) (n := 6) (by norm_num)
    exact this, by rw [← aeval_def]; simp [uniformizer_pow_six_eq_neg_three, map_ofNat]⟩

/-- `π` as an integer. -/
noncomputable def integralUniformizer : PadicIntegers 3 := ⟨uniformizer, isIntegral_uniformizer⟩

/-- `d = π³ = √-3`. -/
noncomputable def sqrtNegThree : 𝕃 := uniformizer ^ 3

lemma sqrtNegThree_sq : sqrtNegThree ^ 2 = -3 := by
  rw [sqrtNegThree, ← pow_mul, uniformizer_pow_six_eq_neg_three]

/-- `β = -π²`, a cube root of `3`. -/
noncomputable def betaL : 𝕃 := -uniformizer ^ 2

lemma betaL_cube : betaL ^ 3 = 3 := by
  rw [betaL, neg_pow, ← pow_mul, uniformizer_pow_six_eq_neg_three]; norm_num

lemma uniformizer_ne_zero : uniformizer ≠ 0 := by
  intro h; have := uniformizer_pow_six_eq_neg_three; rw [h] at this; norm_num at this

lemma betaL_ne_zero : betaL ≠ 0 := by
  rw [betaL, neg_ne_zero]; exact pow_ne_zero _ uniformizer_ne_zero

lemma sqrtNegThree_ne_zero : sqrtNegThree ≠ 0 := pow_ne_zero _ uniformizer_ne_zero

/-- `ζ = (-1 + d)/2`, a primitive cube root of unity. -/
noncomputable def zetaL : 𝕃 := (-1 + sqrtNegThree) / 2

lemma zetaL_sq_add : zetaL ^ 2 + zetaL + 1 = 0 := by
  rw [zetaL]; field_simp; linear_combination sqrtNegThree_sq

lemma zetaL_cube : zetaL ^ 3 = 1 := by
  linear_combination (zetaL - 1) * zetaL_sq_add

lemma zetaL_sq : zetaL ^ 2 = (-1 - sqrtNegThree) / 2 := by
  have := zetaL_sq_add; rw [zetaL] at this ⊢; linear_combination this

lemma zetaL_ne_one : zetaL ≠ 1 := by
  intro h; have := zetaL_sq_add; rw [h] at this; norm_num at this

lemma zetaL_sq_ne_one : zetaL ^ 2 ≠ 1 := by
  intro h
  have h1 := zetaL_sq_add
  have h2 : zetaL = -2 := by linear_combination h1 - h
  rw [h2] at h; norm_num at h

lemma zetaL_ne_sq : zetaL ≠ zetaL ^ 2 := by
  intro h
  have h4 : zetaL * (zetaL - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have := zetaL_cube; rw [h5] at this; norm_num at this
  · exact zetaL_ne_one (sub_eq_zero.mp h5)

lemma exists_gammaL : ∃ x : 𝕃, x ^ 2 = sqrtNegThree := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `γ`, a square root of `d`. -/
noncomputable def gammaL : 𝕃 := exists_gammaL.choose

lemma gammaL_sq : gammaL ^ 2 = sqrtNegThree := exists_gammaL.choose_spec

lemma gammaL_ne_zero : gammaL ≠ 0 := by
  intro h; have :=
      gammaL_sq; rw [h, zero_pow two_ne_zero] at this; exact sqrtNegThree_ne_zero this.symm

lemma exists_sqrtNegOne : ∃ x : 𝕃, x ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- `i`, a square root of `-1`. -/
noncomputable def sqrtNegOne : 𝕃 := exists_sqrtNegOne.choose

lemma sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 := exists_sqrtNegOne.choose_spec

/-! ### Galois action on the elements -/

lemma galois_sqrtNegThree (σ : G) : σ sqrtNegThree = sqrtNegThree ∨ σ sqrtNegThree =
    -sqrtNegThree := by
  apply LocalParameters.sq_eq_sq_cases
  rw [← map_pow, sqrtNegThree_sq, map_neg, map_ofNat]

lemma galois_sqrtNegOne (σ : G) : σ sqrtNegOne = sqrtNegOne ∨ σ sqrtNegOne = -sqrtNegOne := by
  apply LocalParameters.sq_eq_sq_cases
  rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]

lemma galois_zetaL_of_fix {σ : G} (h : σ sqrtNegThree = sqrtNegThree) : σ zetaL = zetaL := by
  rw [zetaL, map_div₀, map_add, map_neg, map_one, map_ofNat, h]

lemma galois_zetaL_of_neg {σ : G} (h : σ sqrtNegThree = -sqrtNegThree) : σ zetaL = zetaL ^ 2 := by
  rw [zetaL_sq, zetaL, map_div₀, map_add, map_neg, map_one, map_ofNat, h]; ring

lemma galois_gammaL_of_fix {σ : G} (h : σ sqrtNegThree = sqrtNegThree) : σ gammaL = gammaL ∨ σ
    gammaL = -gammaL := by
  apply LocalParameters.sq_eq_sq_cases
  rw [← map_pow, gammaL_sq, h]

/-- The cube roots of unity. -/
lemma cube_root_cases {x : 𝕃} (h : x ^ 3 = 1) : x = 1 ∨ x = zetaL ∨ x = zetaL ^ 2 := by
  have hfac : (x - 1) * (x - zetaL) * (x - zetaL ^ 2) = 0 := by
    have h1 := zetaL_sq_add
    have h2 := zetaL_cube
    linear_combination h + (-x ^ 2 + zetaL * x) * h1 - h2
  rcases mul_eq_zero.mp hfac with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.mp h4)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h4))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

lemma galois_betaL_div (σ : G) : (σ betaL / betaL) ^ 3 = 1 := by
  rw [div_pow, ← map_pow, betaL_cube, map_ofNat]
  exact div_self (by norm_num)

/-! ### The sign of `d` -/

open Classical in
/-- `ε(σ) = σ(d)/d ∈ {±1}`. -/
noncomputable def dSign : G →* ℤˣ where
  toFun σ := if σ sqrtNegThree = sqrtNegThree then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne := LocalParameters.ne_neg_self sqrtNegThree_ne_zero
    rcases galois_sqrtNegThree σ with h1 | h1 <;> rcases galois_sqrtNegThree τ with h2 | h2 <;>
      simp [AlgEquiv.mul_apply, h1, h2, map_neg, hne.symm]

lemma dSign_eq_one_iff (σ : G) : dSign σ = 1 ↔ σ sqrtNegThree = sqrtNegThree := by
  simp only [dSign, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; decide

lemma dSign_eq_neg_one_of {σ : G} (h : σ sqrtNegThree = -sqrtNegThree) : dSign σ = -1 := by
  have hne : σ sqrtNegThree ≠ sqrtNegThree :=
      fun h' => LocalParameters.ne_neg_self sqrtNegThree_ne_zero (h'.symm.trans h)
  simp [dSign, hne]

/-- The sign on the Weil group; its kernel is `W_K`, `K = ℚ₃(√-3)`. -/
noncomputable abbrev weilSign : weilGroup 3 →* ℤˣ := dSign.comp (weilGroup 3).subtype

lemma weilSign_eq_one_iff (g : weilGroup 3) : weilSign g = 1 ↔ (g : G) sqrtNegThree =
    sqrtNegThree := dSign_eq_one_iff _

/-! ### The complex characters -/

/-- `ω = (-1 + √3 i)/2`. -/
noncomputable def omegaC : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

lemma omegaC_sq_add : omegaC ^ 2 + omegaC + 1 = 0 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [omegaC]
  linear_combination (-1 / 4 : ℂ) * h3 + (3 / 4 : ℂ) * Complex.I_sq * 0 +
    ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq

lemma omegaC_cube : omegaC ^ 3 = 1 := by linear_combination (omegaC - 1) * omegaC_sq_add

lemma omegaC_ne_one : omegaC ≠ 1 := by
  intro h; have := omegaC_sq_add; rw [h] at this; norm_num at this

open Classical in
/-- The identification `μ₃(ℚ̄₃) → μ₃(ℂ)`, `ζ ↦ ω`. -/
noncomputable def cubeChar (x : 𝕃) : ℂ :=
  if x = 1 then 1 else if x = zetaL then omegaC else omegaC ^ 2

lemma cubeChar_one : cubeChar 1 = 1 := by simp [cubeChar]

lemma cubeChar_zeta : cubeChar zetaL = omegaC := by simp [cubeChar, zetaL_ne_one]

lemma cubeChar_zeta_sq : cubeChar (zetaL ^ 2) = omegaC ^ 2 := by
  rw [cubeChar, ite_eq_right zetaL_sq_ne_one, ite_eq_right zetaL_ne_sq.symm]

lemma zeta_mul_facts : zetaL * zetaL = zetaL ^ 2 ∧ zetaL * zetaL ^ 2 = 1 ∧
    zetaL ^ 2 * zetaL = 1 ∧ zetaL ^ 2 * zetaL ^ 2 = zetaL := by
  have h := zetaL_cube
  refine ⟨by ring, by linear_combination h, by linear_combination h, by
    linear_combination zetaL * h⟩

lemma cubeChar_mul {x y : 𝕃} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) :
    cubeChar (x * y) = cubeChar x * cubeChar y := by
  obtain ⟨m1, m2, m3, m4⟩ := zeta_mul_facts
  have hw := omegaC_cube
  rcases cube_root_cases hx with rfl | rfl | rfl <;>
    rcases cube_root_cases hy with rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, m1, m2, m3, m4, cubeChar_one, cubeChar_zeta, cubeChar_zeta_sq] <;>
    first | ring1 | linear_combination -hw | linear_combination (-omegaC) * hw

/-! ### The character `θ` on `W_K` -/

/-- `θ₃(g) = ι(gβ/β)`. -/
noncomputable def theta3 (g : weilGroup 3) : ℂ := cubeChar ((g : G) betaL / betaL)

open Classical in
/-- `ψ(g) = gγ/γ`. -/
noncomputable def psiC (g : weilGroup 3) : ℂ := if (g : G) gammaL = gammaL then 1 else -1

/-- `χ(g) = i^{deg g}`. -/
noncomputable def chiC (g : weilGroup 3) : ℂ := Complex.I ^ frobDegree g

/-- `θ = θ₃ ψ χ`. -/
noncomputable def thetaC (g : weilGroup 3) : ℂ := theta3 g * psiC g * chiC g

lemma galois_beta_eq (σ : G) : σ betaL = (σ betaL / betaL) * betaL := by
  rw [div_mul_cancel₀ _ betaL_ne_zero]

lemma galois_fix_cube {σ : G} (hσ : σ sqrtNegThree = sqrtNegThree) {x : 𝕃} (hx : x ^ 3 = 1) : σ x =
    x := by
  rcases cube_root_cases hx with rfl | rfl | rfl
  · exact map_one σ
  · exact galois_zetaL_of_fix hσ
  · rw [map_pow, galois_zetaL_of_fix hσ]

lemma theta3_mul (g h : weilGroup 3) (hg : weilSign g = 1) : theta3 (g * h) = theta3 g * theta3
    h := by
  have hg' := (weilSign_eq_one_iff g).mp hg
  have hx := galois_betaL_div (h : G)
  have key : ((g * h : weilGroup 3) : G) betaL / betaL =
      ((h : G) betaL / betaL) * ((g : G) betaL / betaL) := by
    change (g : G) ((h : G) betaL) / betaL = _
    rw [galois_beta_eq (h : G), map_mul, galois_fix_cube hg' hx]
    field_simp [betaL_ne_zero]
  rw [theta3, theta3, theta3, key, cubeChar_mul hx (galois_betaL_div _), mul_comm]

lemma psiC_mul (g h : weilGroup 3) (hg : weilSign g = 1) (hh : weilSign h = 1) :
    psiC (g * h) = psiC g * psiC h := by
  have hg' := (weilSign_eq_one_iff g).mp hg
  have hh' := (weilSign_eq_one_iff h).mp hh
  have hne := LocalParameters.ne_neg_self gammaL_ne_zero
  have hne' : -gammaL ≠ gammaL := fun h => hne h.symm
  have e : ((g * h : weilGroup 3) : G) gammaL = (g : G) ((h : G) gammaL) := rfl
  rcases galois_gammaL_of_fix hg' with h1 | h1 <;> rcases galois_gammaL_of_fix hh' with h2 | h2 <;>
    simp [psiC, h1, h2, map_neg, hne']

lemma chiC_mul (g h : weilGroup 3) : chiC (g * h) = chiC g * chiC h := by
  rw [chiC, chiC, chiC, frobDegree_mul, zpow_add₀ Complex.I_ne_zero]

lemma thetaC_mul (g h : weilGroup 3) (hg : weilSign g = 1) (hh : weilSign h = 1) :
    thetaC (g * h) = thetaC g * thetaC h := by
  rw [thetaC, thetaC, thetaC, theta3_mul g h hg, psiC_mul g h hg hh, chiC_mul]
  ring

lemma frobDegree_one : frobDegree (1 : weilGroup 3) = 0 :=
  frobDegree_of_isPadicInertia (w := 1) isPadicInertia_one

lemma thetaC_one : thetaC 1 = 1 := by
  simp [thetaC, theta3, psiC, chiC, frobDegree_one, div_self betaL_ne_zero, cubeChar_one]

/-! ### `i` and the Frobenius degree -/

lemma isIntegral_sqrtNegOne : IsIntegral ℤ_[3] sqrtNegOne :=
  ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by norm_num), by rw [← aeval_def]; simp [sqrtNegOne_sq]⟩

/-- `i` as an integer. -/
noncomputable def integralSqrtNegOne : PadicIntegers 3 := ⟨sqrtNegOne, isIntegral_sqrtNegOne⟩

lemma sqrtNegOne_pow_three_pow (k : ℕ) : sqrtNegOne ^ (3 ^ k) = (-1) ^ k * sqrtNegOne := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : sqrtNegOne ^ 3 = -sqrtNegOne := by rw [pow_succ, sqrtNegOne_sq]; ring
    calc sqrtNegOne ^ (3 ^ (k + 1)) = (sqrtNegOne ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      _ = ((-1) ^ k) ^ 3 * sqrtNegOne ^ 3 := by rw [ih, mul_pow]
      _ = (-1) ^ (k + 1) * sqrtNegOne := by
        rcases neg_one_pow_eq_or 𝕃 k with h | h <;> rw [h3, h, pow_succ (-1 : 𝕃) k, h] <;> ring

lemma spectralMulAlgNorm_sqrtNegOne : spectralMulAlgNorm ℚ_[3] 𝕃 sqrtNegOne = 1 := by
  have h := congrArg (spectralMulAlgNorm ℚ_[3] 𝕃) sqrtNegOne_sq
  rw [map_pow, map_neg_eq_map, map_one] at h
  have h0 := apply_nonneg (spectralMulAlgNorm ℚ_[3] 𝕃) sqrtNegOne
  nlinarith [sq_nonneg (spectralMulAlgNorm ℚ_[3] 𝕃 sqrtNegOne - 1)]

lemma sign_eq_of_mk_eq {u v : 𝕃} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h : u * sqrtNegOne - v * sqrtNegOne = 0 ∨ spectralMulAlgNorm ℚ_[3] 𝕃
        (u * sqrtNegOne - v * sqrtNegOne) < 1) : u = v := by
  by_contra hne
  have h2 : u * sqrtNegOne - v * sqrtNegOne = 2 * sqrtNegOne ∨ u * sqrtNegOne - v * sqrtNegOne =
      -(2 * sqrtNegOne) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · left; ring
    · right; ring
    · exact absurd rfl hne
  have hN : spectralMulAlgNorm ℚ_[3] 𝕃 (u * sqrtNegOne - v * sqrtNegOne) = 1 := by
    have h2n : spectralMulAlgNorm ℚ_[3] 𝕃 (2 : 𝕃) = 1 := by
      rw [← map_ofNat (algebraMap ℚ_[3] 𝕃) 2, spectralMulAlgNorm_def, spectralNorm_extends]
      have hle : ‖(2 : ℚ_[3])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := 3) 2
      refine le_antisymm hle (not_lt.mp fun h => ?_)
      have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by exact_mod_cast Padic.norm_p (p := 3)
      have : ‖(1 : ℚ_[3])‖ ≤ max ‖(3 : ℚ_[3])‖ ‖(-(2 : ℚ_[3]))‖ := by
        rw [show (1 : ℚ_[3]) = 3 + -2 by norm_num]; exact Padic.nonarchimedean _ _
      rw [norm_one, norm_neg, h3] at this
      have : (1 : ℝ) < 1 := lt_of_le_of_lt this (max_lt (by norm_num) h)
      linarith
    rcases h2 with h2 | h2 <;> rw [h2]
    · rw [map_mul, h2n, spectralMulAlgNorm_sqrtNegOne, one_mul]
    · rw [map_neg_eq_map, map_mul, h2n, spectralMulAlgNorm_sqrtNegOne, one_mul]
  rcases h with h | h
  · have : spectralMulAlgNorm ℚ_[3] 𝕃 (u * sqrtNegOne - v * sqrtNegOne) = 0 := by rw [h, map_zero]
    linarith
  · linarith

/-- `w(i) = (-1)^{deg w} i` (for `p = 3`, the Frobenius acts on `i` as `i ↦ i³ = -i`). -/
lemma galois_sqrtNegOne_frob (w : weilGroup 3) : (w : G) sqrtNegOne = (-1 : 𝕃) ^ frobDegree w *
    sqrtNegOne := by
  obtain ⟨a, b, hab, hrel⟩ := hasFrobeniusDegree_frobDegree w
  have hrel' := hrel integralSqrtNegOne
  set mk := Ideal.Quotient.mk (padicMaximalIdeal 3)
  have hpow : ∀ (y : PadicIntegers 3) (k : ℕ), (y ^ k : PadicIntegers 3).val = y.val ^ k :=
    fun y k => rfl
  obtain ⟨u, hu, hwu⟩ : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧ (w : G) sqrtNegOne = u * sqrtNegOne := by
    rcases galois_sqrtNegOne (w : G) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  -- the relation, in `𝒪`
  have hodd : Odd (3 ^ a) := Odd.pow (by decide)
  have hu3 : u ^ (3 ^ a) = u := by
    rcases hu with rfl | rfl
    · simp
    · exact hodd.neg_one_pow
  have hL :
      ((galoisOnIntegers (w : G) integralSqrtNegOne) ^ (3 ^ a) - integralSqrtNegOne ^ (3 ^ b) :
      PadicIntegers 3).val =
      (u * (-1) ^ a) * sqrtNegOne - ((-1) ^ b) * sqrtNegOne := by
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    change ((w : G) sqrtNegOne) ^ (3 ^ a) - sqrtNegOne ^ (3 ^ b) = _
    rw [hwu, mul_pow, hu3, sqrtNegOne_pow_three_pow, sqrtNegOne_pow_three_pow]
    ring
  have hmem : (galoisOnIntegers (w : G) integralSqrtNegOne) ^ (3 ^ a) - integralSqrtNegOne ^
      (3 ^ b) ∈ padicMaximalIdeal 3 := by
    rw [← Ideal.Quotient.eq]
    rw [← mk.map_pow, ← mk.map_pow] at hrel'
    exact hrel'
  have hlt := (mem_padicMaximalIdeal_iff _).mp hmem
  rw [hL] at hlt
  have hsgn : u * (-1) ^ a = (-1) ^ b := by
    refine sign_eq_of_mk_eq ?_ ?_ (Or.inr hlt)
    · rcases hu with rfl | rfl <;> rcases neg_one_pow_eq_or 𝕃 a with h | h <;> rw [h] <;> simp
    · exact neg_one_pow_eq_or 𝕃 b
  rw [hwu, ← hab, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have : ((-1 : 𝕃) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; norm_num
  have hu' : u = (-1) ^ b * (-1) ^ a := by
    calc u = u * ((-1) ^ a * (-1) ^ a) := by rw [this, mul_one]
      _ = (-1) ^ b * (-1) ^ a := by rw [← mul_assoc, hsgn]
  rw [hu']
  congr 1
  rw [div_eq_mul_inv]
  congr 1
  rcases neg_one_pow_eq_or 𝕃 a with h | h <;> rw [h] <;> norm_num

/-! ### The inertia elements `s` and `a` -/

lemma norm_neg_three : ‖(-3 : ℚ_[3])‖ = ((3 : ℕ) : ℝ)⁻¹ := by
  rw [norm_neg]; exact_mod_cast Padic.norm_p (p := 3)

lemma exists_s : ∃ σ : G, IsPadicInertia σ ∧ σ uniformizer = -uniformizer :=
  exists_inertia_of_radical (by norm_num : 0 < 6) integralUniformizer uniformizer_pow_six
                                 norm_neg_three
    (by rw [Even.neg_pow (by decide), uniformizer_pow_six])

lemma exists_a : ∃ σ : G, IsPadicInertia σ ∧ σ uniformizer = zetaL * uniformizer :=
  exists_inertia_of_radical (by norm_num : 0 < 6) integralUniformizer uniformizer_pow_six
                                 norm_neg_three
    (by rw [mul_pow, show zetaL ^ 6 = (zetaL ^ 3) ^ 2 by ring, zetaL_cube, one_pow, one_mul,
      uniformizer_pow_six])

lemma inertia_mem_weil {σ : G} (h : IsPadicInertia σ) : σ ∈ weilGroup 3 :=
  ⟨0, 0, (isPadicInertia_iff_frobeniusRelation σ).mp h⟩

/-- The inertia element `s`, `s π = -π`. -/
noncomputable def inertiaS : weilGroup 3 :=
    ⟨exists_s.choose, inertia_mem_weil exists_s.choose_spec.1⟩

/-- The inertia element `a`, `a π = ζ π`. -/
noncomputable def inertiaA : weilGroup 3 :=
    ⟨exists_a.choose, inertia_mem_weil exists_a.choose_spec.1⟩

lemma inertiaS_inertia : IsPadicInertia (inertiaS : G) := exists_s.choose_spec.1

lemma inertiaA_inertia : IsPadicInertia (inertiaA : G) := exists_a.choose_spec.1

lemma inertiaS_pi : (inertiaS : G) uniformizer = -uniformizer := exists_s.choose_spec.2

lemma inertiaA_pi : (inertiaA : G) uniformizer = zetaL * uniformizer := exists_a.choose_spec.2

lemma inertiaS_d : (inertiaS : G) sqrtNegThree = -sqrtNegThree := by
  rw [sqrtNegThree, map_pow, inertiaS_pi]; ring

lemma inertiaS_beta : (inertiaS : G) betaL = betaL := by
  rw [betaL, map_neg, map_pow, inertiaS_pi]; ring

lemma inertiaS_deg : frobDegree inertiaS = 0 := frobDegree_of_isPadicInertia inertiaS_inertia

lemma inertiaS_i : (inertiaS : G) sqrtNegOne = sqrtNegOne := by
  rw [galois_sqrtNegOne_frob, inertiaS_deg, zpow_zero, one_mul]

lemma inertiaS_weilSign : weilSign inertiaS = -1 := dSign_eq_neg_one_of inertiaS_d

lemma inertiaS_gamma : (inertiaS : G) gammaL = sqrtNegOne * gammaL ∨ (inertiaS : G) gammaL =
    -(sqrtNegOne * gammaL) := by
  apply LocalParameters.sq_eq_sq_cases
  rw [← map_pow, gammaL_sq, inertiaS_d, mul_pow, sqrtNegOne_sq, gammaL_sq]; ring

lemma sWinv_d : (inertiaS : G)⁻¹ sqrtNegThree = -sqrtNegThree := by
  apply LocalParameters.inv_apply_eq; rw [map_neg, inertiaS_d, neg_neg]

lemma sWinv_beta : (inertiaS : G)⁻¹ betaL = betaL := LocalParameters.inv_apply_eq inertiaS_beta

lemma sWinv_i : (inertiaS : G)⁻¹ sqrtNegOne = sqrtNegOne := LocalParameters.inv_apply_eq inertiaS_i

lemma frobDegree_conj (g : weilGroup 3) : frobDegree (inertiaS⁻¹ * g * inertiaS) = frobDegree
    g := by
  have h : frobDegree inertiaS⁻¹ + frobDegree inertiaS = 0 := by
    rw [← frobDegree_mul, inv_mul_cancel, frobDegree_one]
  rw [frobDegree_mul, frobDegree_mul]; linarith

lemma weilSign_conj (g : weilGroup 3) : weilSign (inertiaS⁻¹ * g * inertiaS) = weilSign g := by
  simp only [map_mul, map_inv, inertiaS_weilSign]; rw [mul_comm, ← mul_assoc]; simp

lemma coe_conj (g : weilGroup 3) : ((inertiaS⁻¹ * g * inertiaS : weilGroup 3) : G) =
    (inertiaS : G)⁻¹ * g * inertiaS :=
  rfl

/-! ### The two relations -/

lemma cubeChar_inv_mul {x : 𝕃} (hx : x ^ 3 = 1) :
    cubeChar ((inertiaS : G)⁻¹ x) * cubeChar x = 1 := by
  have hz : (inertiaS : G)⁻¹ zetaL = zetaL ^ 2 := galois_zetaL_of_neg sWinv_d
  obtain ⟨m1, m2, m3, m4⟩ := zeta_mul_facts
  have hw := omegaC_cube
  rcases cube_root_cases hx with rfl | rfl | rfl
  · rw [map_one, cubeChar_one, one_mul]
  · rw [hz, cubeChar_zeta_sq, cubeChar_zeta]; linear_combination hw
  · rw [map_pow, hz, ← pow_mul, show zetaL ^ (2 * 2) = zetaL ^ 2 * zetaL ^ 2 by ring, m4,
      cubeChar_zeta, cubeChar_zeta_sq]; linear_combination hw

lemma theta3_conj (g : weilGroup 3) :
    theta3 (inertiaS⁻¹ * g * inertiaS) * theta3 g = 1 := by
  have hx := galois_betaL_div (g : G)
  have key : ((inertiaS⁻¹ * g * inertiaS : weilGroup 3) : G) betaL / betaL =
      (inertiaS : G)⁻¹ ((g : G) betaL / betaL) := by
    rw [coe_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, inertiaS_beta, galois_beta_eq (g : G),
      map_mul, sWinv_beta]
    field_simp [betaL_ne_zero]
  rw [theta3, theta3, key, cubeChar_inv_mul hx]

lemma exists_sign_inertiaS_gammaL : ∃ e : 𝕃, (e = 1 ∨ e = -1) ∧ (inertiaS : G) gammaL = e *
    sqrtNegOne * gammaL := by
  rcases inertiaS_gamma with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩

lemma gamma_conj (g : weilGroup 3) (hg : (g : G) sqrtNegThree = sqrtNegThree) :
    ((inertiaS⁻¹ * g * inertiaS : weilGroup 3) : G) gammaL = (-1 : 𝕃) ^ frobDegree g * (g : G)
        gammaL := by
  obtain ⟨e, he, hse⟩ := exists_sign_inertiaS_gammaL
  obtain ⟨u, hu, hgu⟩ : ∃ u : 𝕃, (u = 1 ∨ u = -1) ∧ (g : G) gammaL = u * gammaL := by
    rcases galois_gammaL_of_fix hg with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hinv : (inertiaS : G)⁻¹ gammaL = -e * sqrtNegOne * gammaL := by
    apply LocalParameters.inv_apply_eq
    rw [map_mul, map_mul, map_neg, LocalParameters.map_sign he, inertiaS_i, hse]
    have : -e * sqrtNegOne * (e * sqrtNegOne * gammaL) = -(e * e) * sqrtNegOne ^ 2 * gammaL := by
      ring
    rw [this, he2, sqrtNegOne_sq]; ring
  have hn := LocalParameters.neg_one_zpow_cases (p := 3) (frobDegree g)
  set n := frobDegree g
  have h1 : (g : G) (e * sqrtNegOne * gammaL) = e * ((-1) ^ n * sqrtNegOne) * (u * gammaL) := by
    rw [map_mul, map_mul, LocalParameters.map_sign he, galois_sqrtNegOne_frob, hgu]
  have h2 : (inertiaS : G)⁻¹ (e * ((-1) ^ n * sqrtNegOne) * (u * gammaL)) =
      e * ((-1) ^ n * sqrtNegOne) * (u * (-e * sqrtNegOne * gammaL)) := by
    simp only [map_mul]
    rw [LocalParameters.map_sign he, LocalParameters.map_sign hn, sWinv_i,
      LocalParameters.map_sign hu, hinv]
  rw [coe_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hse, h1, h2, hgu]
  have : e * ((-1) ^ n * sqrtNegOne) * (u * (-e * sqrtNegOne * gammaL)) =
      -(e * e) * sqrtNegOne ^ 2 * ((-1) ^ n * (u * gammaL)) := by ring
  rw [this, he2, sqrtNegOne_sq]; ring

lemma psiC_sq (g : weilGroup 3) : psiC g * psiC g = 1 := by
  unfold psiC; split_ifs <;> norm_num

lemma chiC_conj (g : weilGroup 3) :
    chiC (inertiaS⁻¹ * g * inertiaS) * chiC g = (-1 : ℂ) ^ frobDegree g := by
  rw [chiC, chiC, frobDegree_conj, ← mul_zpow, Complex.I_mul_I]

lemma psiC_conj (g : weilGroup 3) (hg : weilSign g = 1) :
    psiC (inertiaS⁻¹ * g * inertiaS) * psiC g = (-1 : ℂ) ^ frobDegree g := by
  have hg' := (weilSign_eq_one_iff g).mp hg
  have hc := gamma_conj g hg'
  have hne := LocalParameters.ne_neg_self gammaL_ne_zero
  have hne' : -gammaL ≠ gammaL := fun h => hne h.symm
  rcases Int.even_or_odd (frobDegree g) with hn | hn
  · rw [hn.neg_one_zpow, one_mul] at hc
    rw [hn.neg_one_zpow, psiC, psiC, hc]
    split_ifs <;> norm_num
  · rw [hn.neg_one_zpow, neg_one_mul] at hc
    rw [hn.neg_one_zpow, psiC, psiC, hc]
    rcases galois_gammaL_of_fix hg' with h | h <;> simp [h, hne']

/-- **Anti-invariance**: `θ(s⁻¹ g s) θ(g) = 1` on `W_K`. -/
lemma thetaC_conj (g : weilGroup 3) (hg : weilSign g = 1) :
    thetaC (inertiaS⁻¹ * g * inertiaS) * thetaC g = 1 := by
  have h1 := theta3_conj g
  have h2 := psiC_conj g hg
  have h3 := chiC_conj g
  have h4 : ((-1 : ℂ) ^ frobDegree g) * (-1) ^ frobDegree g = 1 := by
    rw [← mul_zpow]; norm_num
  calc thetaC (inertiaS⁻¹ * g * inertiaS) * thetaC g
      = (theta3 (inertiaS⁻¹ * g * inertiaS) * theta3 g) *
          (psiC (inertiaS⁻¹ * g * inertiaS) * psiC g) *
          (chiC (inertiaS⁻¹ * g * inertiaS) * chiC g) := by unfold thetaC; ring
    _ = 1 := by rw [h1, h2, h3, one_mul, h4]

lemma weilSign_inertiaS_sq : weilSign (inertiaS * inertiaS) = 1 := by
  rw [map_mul, inertiaS_weilSign]; rfl

/-- `θ(s²) = -1`. -/
lemma thetaC_inertiaS_sq : thetaC (inertiaS * inertiaS) = -1 := by
  obtain ⟨e, he, hse⟩ := exists_sign_inertiaS_gammaL
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hb : ((inertiaS * inertiaS : weilGroup 3) : G) betaL / betaL = 1 := by
    change (inertiaS : G) ((inertiaS : G) betaL) / betaL = 1
    rw [inertiaS_beta, inertiaS_beta, div_self betaL_ne_zero]
  have hg : ((inertiaS * inertiaS : weilGroup 3) : G) gammaL = -gammaL := by
    change (inertiaS : G) ((inertiaS : G) gammaL) = -gammaL
    rw [hse, map_mul, map_mul, LocalParameters.map_sign he, inertiaS_i, hse]
    have : e * sqrtNegOne * (e * sqrtNegOne * gammaL) = (e * e) * sqrtNegOne ^ 2 * gammaL := by ring
    rw [this, he2, sqrtNegOne_sq]; ring
  have hne : -gammaL ≠ gammaL := fun h => LocalParameters.ne_neg_self gammaL_ne_zero h.symm
  have hdeg : frobDegree (inertiaS * inertiaS) = 0 := by rw [frobDegree_mul, inertiaS_deg]; rfl
  rw [thetaC, theta3, psiC, chiC, hb, cubeChar_one, ite_eq_right (by rw [hg]; exact hne), hdeg]
  norm_num

/-! ### Finiteness of the values -/

/-- The finite set of values of `θ`. -/
noncomputable def thetaValues : Set ℂ :=
  (fun t : ℂ × ℂ × ℂ => t.1 * t.2.1 * t.2.2) ''
    (({1, omegaC, omegaC ^ 2} : Set ℂ) ×ˢ ({1, -1} : Set ℂ) ×ˢ
      ({1, Complex.I, -1, -Complex.I} : Set ℂ))

lemma thetaValues_finite : thetaValues.Finite :=
  Set.Finite.image _ ((Set.toFinite _).prod ((Set.toFinite _).prod (Set.toFinite _)))

lemma thetaC_mem (g : weilGroup 3) : thetaC g ∈ thetaValues := by
  refine ⟨(theta3 g, psiC g, chiC g), ⟨?_, ?_, I_zpow_mem _⟩, rfl⟩
  · unfold theta3 cubeChar; split_ifs <;> simp
  · unfold psiC; split_ifs <;> simp

lemma indEntry_mem (g : weilGroup 3) : indEntry weilSign thetaC g ∈ insert 0 thetaValues := by
  unfold indEntry; split_ifs
  · exact Set.mem_insert_of_mem _ (thetaC_mem g)
  · exact Set.mem_insert _ _

/-! ### The parameter -/

/-- `ρ = Ind θ` as a homomorphism to the matrices. -/
noncomputable def rhoMat : weilGroup 3 →* Matrix (Fin 2) (Fin 2) ℂ :=
  indMatHom (ε := weilSign) (s := inertiaS) (f := thetaC) inertiaS_weilSign thetaC_one
    (fun g h hg hh => thetaC_mul g h hg hh)

/-- `ρ = Ind θ`. -/
noncomputable def rhoW : weilGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) ℂ := rhoMat.toHomUnits

lemma rhoW_val (w : weilGroup 3) :
    ((rhoW w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      indMat weilSign inertiaS thetaC w := rfl

lemma rhoW_range_finite : (Set.range rhoW).Finite := by
  refine ((finite_matrices_of_entries (Set.Finite.insert 0 thetaValues_finite)).preimage
    (Function.Injective.injOn (fun a b h => Units.ext h))).subset ?_
  rintro _ ⟨w, rfl⟩
  change ∀ i j, (indMat weilSign inertiaS thetaC w) i j ∈ insert 0 thetaValues
  intro i j
  rw [indMat]
  fin_cases i <;> fin_cases j <;> exact indEntry_mem _

/-- The stabilizer of an element, as an open subgroup. -/
noncomputable def stabOpen (x : 𝕃) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G x, stabilizer_isOpen_of_isIntegral (K := ℚ_[3]) _⟩

/-- The open subgroup fixing `π`, `γ`, `i`. -/
noncomputable def stabSubgroup : OpenSubgroup G :=
    stabOpen uniformizer ⊓ stabOpen gammaL ⊓ stabOpen sqrtNegOne

lemma rhoW_trivial (w : weilGroup 3) (hw : IsPadicInertia (w : G)) (hU : (w : G) ∈ stabSubgroup) :
    rhoW w = 1 := by
  obtain ⟨⟨hpi, hgam⟩, -⟩ := hU
  have hpi' : (w : G) uniformizer = uniformizer := hpi
  have hgam' : (w : G) gammaL = gammaL := hgam
  have hd : (w : G) sqrtNegThree = sqrtNegThree := by rw [sqrtNegThree, map_pow, hpi']
  have he : weilSign w = 1 := (weilSign_eq_one_iff w).mpr hd
  have hb : (w : G) betaL / betaL = 1 := by
    rw [betaL, map_neg, map_pow, hpi', div_self
        (neg_ne_zero.mpr (pow_ne_zero _ uniformizer_ne_zero))]
  have hdeg := frobDegree_of_isPadicInertia hw
  have ht : thetaC w = 1 := by simp [thetaC, theta3, psiC, chiC, hb, hgam', hdeg, cubeChar_one]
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

/-- The parameter at `p = 3`. -/
noncomputable def rho3 : PadicLocalParameter 3 2 :=
  PadicLocalParameter.ofFinite rhoW rhoW_range_finite stabSubgroup rhoW_trivial

lemma inertiaA_d : (inertiaA : G) sqrtNegThree = sqrtNegThree := by
  rw [sqrtNegThree, map_pow, inertiaA_pi, mul_pow, zetaL_cube, one_mul]

lemma inertiaA_weilSign : weilSign inertiaA = 1 := (weilSign_eq_one_iff inertiaA).mpr inertiaA_d

lemma thetaC_inertiaA_sq : (thetaC inertiaA) ^ 2 ≠ 1 := by
  have hb : (inertiaA : G) betaL / betaL = zetaL ^ 2 := by
    rw [betaL, map_neg, map_pow, inertiaA_pi, neg_div, ← neg_div, mul_pow,
      neg_div_neg_eq, mul_div_assoc, div_self (pow_ne_zero _ uniformizer_ne_zero), mul_one]
  have hdeg : frobDegree inertiaA = 0 := frobDegree_of_isPadicInertia inertiaA_inertia
  have hp := psiC_sq inertiaA
  have hval : thetaC inertiaA = omegaC ^ 2 * psiC inertiaA := by
    simp [thetaC, theta3, chiC, hb, hdeg, cubeChar_zeta_sq]
  rw [hval, mul_pow, show psiC inertiaA ^ 2 = psiC inertiaA * psiC inertiaA by
      ring, hp, mul_one, ← pow_mul,
    show (2 * 2 : ℕ) = 3 + 1 by norm_num, pow_succ, omegaC_cube, one_mul]
  exact omegaC_ne_one

/-- **A parameter with trivial symmetric square at `p = 3`.** -/
theorem isSqTrivialParameter_rho3 : IsSqTrivialParameter rho3 := by
  have hdet : ∀ w : weilGroup 3, Matrix.det (((rho3.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun w =>
    indMat_det inertiaS_weilSign thetaC_one (fun g h hg hh => thetaC_mul g h hg hh) thetaC_conj
      thetaC_inertiaS_sq w
  have ha := thetaC_conj inertiaA inertiaA_weilSign
  have hθa : thetaC inertiaA ≠ 0 := fun h => by rw [h, mul_zero] at ha; exact zero_ne_one ha
  refine isSqTrivialParameter_of_inertia rho3 hdet inertiaA inertiaS inertiaA_inertia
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

/-- **Existence at `p = 3`** of a parameter with trivial symmetric square. -/
theorem sqTrivialParameter_exists_three :
    ∃ ρ : PadicLocalParameter 3 2, IsSqTrivialParameter ρ := ⟨rho3, isSqTrivialParameter_rho3⟩


end AnalyticRankExpDecay.LocalParameters.AtThree

end
