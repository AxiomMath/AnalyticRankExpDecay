module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

public import AnalyticRankExpDecay.Twists.Primitive.Newform

import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# The Atkin–Lehner operator `W_{q²}` on a twist by a primitive quadratic character

Let `f` be a form on `Γ₀(N)`, `ψ` a primitive quadratic Dirichlet character modulo `q` with
`(N, q) = 1`, and `F = f ⊗ ψ` the twist, of level `L = N q²`. For the Atkin–Lehner matrix
`W = !![q², y; N q², q² w]` (`q² w - N y = 1`) of level `L` for `Q = q²` and a unit `u` modulo
`q`, `[1, u/q; 0, 1] W = q · γ_u [1, v/q; 0, 1]` with `γ_u ∈ Γ₀(N)` and `v ≡ y (u N)⁻¹ (mod q)`.
Since `𝓕ψ = G(ψ) ψ⁻¹(-·)` vanishes off the units and `𝓕ψ(u) = ψ(y N) 𝓕ψ(v)`, reindexing the
twist sum gives `F ∣[k] W = q^{k-2} ψ(y N) • F`.

## Main results

* `isAtkinLehnerMatrix_twistALMatrix`: `W` is an Atkin–Lehner matrix of level `N q²` for `q²`.
* `upperRightHom_mul_atkinLehnerGL`: `[1, u/q; 0, 1] W = q · γ_u [1, v/q; 0, 1]`.
* `dft_kroneckerCharAbs_twistVmap`: `𝓕ψ(a) = ψ(y N) 𝓕ψ(v(a))`.
* `twist_slash_atkinLehnerGL`: `(g ⊗ ψ_D) ∣[k] W = q^{k-2} ψ(y N) • (g ⊗ ψ_D)`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan 11, Iwanami Shoten and Princeton University Press, 1971, Prop. 3.64.
* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243, §3.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 7 (twisting automorphic forms).
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open Matrix.GeneralLinearGroup (upperRightHom)

open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay

open TauCeti

/-! ### The Atkin–Lehner matrix -/

/-- The Atkin–Lehner matrix `!![q², y; N q², q² w]`. -/
def twistALMatrix (q N : ℕ) (y w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(q : ℤ) ^ 2, y; (N : ℤ) * q ^ 2, (q : ℤ) ^ 2 * w]

/-- `!![q², y; N q², q² w]` is an Atkin–Lehner matrix of level `N q²` for `q²` when
`q² w - N y = 1`. -/
theorem isAtkinLehnerMatrix_twistALMatrix {q N : ℕ} {y w : ℤ}
    (h : (q : ℤ) ^ 2 * w - N * y = 1) :
    IsAtkinLehnerMatrix (N * q * q) (q * q) (twistALMatrix q N y w) where
  dvd_apply_zero_zero := by
    change ((q * q : ℕ) : ℤ) ∣ (q : ℤ) ^ 2
    exact ⟨1, by push_cast; ring⟩
  dvd_apply_one_zero := by
    change ((N * q * q : ℕ) : ℤ) ∣ (N : ℤ) * q ^ 2
    exact ⟨1, by push_cast; ring⟩
  dvd_apply_one_one := by
    change ((q * q : ℕ) : ℤ) ∣ (q : ℤ) ^ 2 * w
    exact ⟨w, by push_cast; ring⟩
  det_eq := by
    rw [twistALMatrix, Matrix.det_fin_two_of]
    push_cast
    linear_combination (q : ℤ) ^ 2 * h

/-- Bézout data for `q²` and `N` coprime. -/
theorem exists_twistAL_bezout {q N : ℕ} (h : Nat.Coprime N q) :
    ∃ y w : ℤ, (q : ℤ) ^ 2 * w - N * y = 1 := by
  have hc : Nat.Coprime (q ^ 2) N := (Nat.Coprime.pow_left 2 h.symm)
  have := Int.gcd_eq_gcd_ab ((q : ℤ) ^ 2) N
  refine ⟨-Int.gcdB ((q : ℤ) ^ 2) N, Int.gcdA ((q : ℤ) ^ 2) N, ?_⟩
  have h1 : Int.gcd ((q : ℤ) ^ 2) N = 1 := by
    rw [show ((q : ℤ) ^ 2) = ((q ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.gcd_natCast_natCast]
    exact hc
  rw [h1] at this
  push_cast at this
  linear_combination -this

/-- The matrix `γ_u = !![q + u N, b; N q, q w - N v]` of `SL(2, ℤ)`. -/
def twistALGamma (q N : ℕ) (y w : ℤ) (u v : ℕ) (b : ℤ)
    (h : (q : ℤ) ^ 2 * w - N * y = 1) (hb : (q : ℤ) * b = y + u * q * w - (q + u * N) * v) :
    SL(2, ℤ) :=
  ⟨!![(q : ℤ) + u * N, b; (N : ℤ) * q, q * w - N * v], by
    rw [Matrix.det_fin_two_of]
    linear_combination h - (N : ℤ) * hb⟩

theorem twistALGamma_mem_Gamma0 {q N : ℕ} {y w : ℤ} {u v : ℕ} {b : ℤ}
    (h : (q : ℤ) ^ 2 * w - N * y = 1) (hb : (q : ℤ) * b = y + u * q * w - (q + u * N) * v) :
    twistALGamma q N y w u v b h hb ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [twistALGamma]

theorem coe_mapGL_twistALGamma {q N : ℕ} {y w : ℤ} {u v : ℕ} {b : ℤ}
    (h : (q : ℤ) ^ 2 * w - N * y = 1) (hb : (q : ℤ) * b = y + u * q * w - (q + u * N) * v) :
    ((mapGL ℝ (twistALGamma q N y w u v b h hb) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(q : ℝ) + u * N, b; N * q, q * w - N * v] := by
  rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistALGamma]

/-- **The matrix identity** `[1, u/q; 0, 1] W = q · (γ_u [1, v/q; 0, 1])`. -/
theorem upperRightHom_mul_atkinLehnerGL {q N : ℕ} (hq : 0 < q) {y w : ℤ} {u v : ℕ} {b : ℤ}
    (h : (q : ℤ) ^ 2 * w - N * y = 1) (hb : (q : ℤ) * b = y + u * q * w - (q + u * N) * v) :
    upperRightHom ((u : ℝ) / q) *
        atkinLehnerGL (Nat.mul_pos hq hq) (isAtkinLehnerMatrix_twistALMatrix h) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ) (by positivity)) *
        (mapGL ℝ (twistALGamma q N y w u v b h hb) * upperRightHom ((v : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hbR : (q : ℝ) * b = y + u * q * w - (q + u * N) * v := by exact_mod_cast hb
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_mul, coe_mapGL_twistALGamma]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twistALMatrix,
      Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.GeneralLinearGroup.coe_scalar,
      coe_atkinLehnerGL, Matrix.natCast_apply,
      Matrix.map_apply] <;>
    field_simp <;>
    first
    | ring1
    | linear_combination hbR
    | linear_combination -hbR

/-! ### Slashing a `Γ₀(N)`-invariant function -/

theorem det_map_intCast_pos (γ : SL(2, ℤ)) :
    0 < ((γ : Matrix (Fin 2) (Fin 2) ℤ).map fun x : ℤ => (x : ℝ)).det := by
  have : ((γ : Matrix (Fin 2) (Fin 2) ℤ).map fun x : ℤ => (x : ℝ)).det = 1 := by
    rw [show (fun x : ℤ => (x : ℝ)) = ⇑(Int.castRingHom ℝ) from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, γ.det_coe, map_one]
  rw [this]
  exact one_pos

/-- For a `Γ₀(N)`-invariant `F`, `F ∣ ([1, u/q; 0, 1] W) = q^{k-2} • (F ∣ [1, v/q; 0, 1])`. -/
theorem slash_upperRightHom_mul_atkinLehnerGL {q N : ℕ} (hq : 0 < q) {y w : ℤ} {u v : ℕ} {b : ℤ}
    (h : (q : ℤ) ^ 2 * w - N * y = 1) (hb : (q : ℤ) * b = y + u * q * w - (q + u * N) * v)
    {k : ℤ} (F : ℍ → ℂ) (hF : ∀ γ ∈ Gamma0 N, F ∣[k] mapGL ℝ γ = F) :
    F ∣[k] (upperRightHom ((u : ℝ) / q) *
        atkinLehnerGL (Nat.mul_pos hq hq) (isAtkinLehnerMatrix_twistALMatrix h)) =
      ((q : ℂ) ^ (k - 2)) • (F ∣[k] upperRightHom ((v : ℝ) / q)) := by
  rw [upperRightHom_mul_atkinLehnerGL hq h hb, SlashAction.slash_mul, ModularForm.slash_scalar,
    SlashAction.slash_mul,
    ModularForm.smul_slash_of_det_pos k (by simpa using det_map_intCast_pos _),
    hF _ (twistALGamma_mem_Gamma0 h hb)]
  simp

/-! ### The reindexing map on residues -/

open scoped Classical in
/-- `v(a) = y (a N)⁻¹` on units modulo `q`, the identity on non-units. -/
noncomputable def twistVmap (q N : ℕ) (y : ℤ) (a : ZMod q) : ZMod q :=
  if IsUnit a then (y : ZMod q) * (a * N)⁻¹ else a

section Vmap

variable {q N : ℕ} {y : ℤ}

theorem isUnit_natCast_of_mul_eq_neg_one (hyN : (y : ZMod q) * N = -1) : IsUnit (N : ZMod q) :=
  isUnit_iff_exists_inv.mpr ⟨-(y : ZMod q), by linear_combination -hyN⟩

theorem isUnit_intCast_of_mul_eq_neg_one (hyN : (y : ZMod q) * N = -1) : IsUnit (y : ZMod q) :=
  isUnit_iff_exists_inv.mpr ⟨-(N : ZMod q), by linear_combination -hyN⟩

theorem isUnit_twistVmap (hyN : (y : ZMod q) * N = -1) {a : ZMod q} (ha : IsUnit a) :
    IsUnit (twistVmap q N y a) := by
  rw [twistVmap, ite_eq_left ha]
  obtain ⟨u, hu⟩ := ha.mul (isUnit_natCast_of_mul_eq_neg_one hyN)
  rw [← hu, ZMod.inv_coe_unit]
  exact (isUnit_intCast_of_mul_eq_neg_one hyN).mul (Units.isUnit _)

theorem twistVmap_twistVmap (hyN : (y : ZMod q) * N = -1) (a : ZMod q) :
    twistVmap q N y (twistVmap q N y a) = a := by
  by_cases ha : IsUnit a
  · rw [twistVmap, ite_eq_left (isUnit_twistVmap hyN ha), twistVmap, ite_eq_left ha]
    obtain ⟨ua, rfl⟩ := ha
    obtain ⟨uN, huN⟩ := isUnit_natCast_of_mul_eq_neg_one hyN
    obtain ⟨uy, huy⟩ := isUnit_intCast_of_mul_eq_neg_one hyN
    rw [← huN, ← huy, ← Units.val_mul, ZMod.inv_coe_unit, ← Units.val_mul, ← Units.val_mul,
      ZMod.inv_coe_unit, ← Units.val_mul]
    congr 1
    simp [mul_assoc, mul_comm, mul_left_comm]
  · have e : twistVmap q N y a = a := by rw [twistVmap, ite_eq_right ha]
    rw [e, e]

theorem twistVmap_involutive (hyN : (y : ZMod q) * N = -1) :
    Function.Involutive (twistVmap q N y) :=
  twistVmap_twistVmap hyN

/-- On a unit, `y - a N v(a) = 0` modulo `q`. -/
theorem intCast_sub_mul_twistVmap (hyN : (y : ZMod q) * N = -1) {a : ZMod q} (ha : IsUnit a) :
    (y : ZMod q) - a * N * twistVmap q N y a = 0 := by
  rw [twistVmap, ite_eq_left ha]
  have hu := ha.mul (isUnit_natCast_of_mul_eq_neg_one hyN)
  have := ZMod.mul_inv_of_unit _ hu
  linear_combination (-(y : ZMod q)) * this


end Vmap

/-! ### The Fourier transform of the character under `v` -/

section Char

variable {D : ℤ} (hD : IsFundamental D) [NeZero D.natAbs]

omit [NeZero D.natAbs] in
theorem kroneckerCharAbs_inv : (kroneckerCharAbs D hD)⁻¹ = kroneckerCharAbs D hD :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact kroneckerCharAbs_sq hD)

/-- `𝓕ψ(a) = ψ(y N) 𝓕ψ(v(a))`, for `ψ` the primitive quadratic Kronecker character. -/
theorem dft_kroneckerCharAbs_twistVmap (hprim : (kroneckerCharAbs D hD).IsPrimitive)
    {N : ℕ} {y : ℤ} (hyN : (y : ZMod D.natAbs) * N = -1) (a : ZMod D.natAbs) :
    ZMod.dft (⇑(kroneckerCharAbs D hD)) a =
      kroneckerCharAbs D hD ((y : ZMod D.natAbs) * N) *
        ZMod.dft (⇑(kroneckerCharAbs D hD)) (twistVmap D.natAbs N y a) := by
  set ψ := kroneckerCharAbs D hD
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hprim.fourierTransform_eq_inv_mul_gaussSum,
    kroneckerCharAbs_inv]
  by_cases ha : IsUnit a
  · rw [twistVmap, ite_eq_left ha]
    have hN := isUnit_natCast_of_mul_eq_neg_one hyN
    have hy := isUnit_intCast_of_mul_eq_neg_one hyN
    have e1 := kroneckerCharAbs_sq_of_isUnit hD hy
    have e2 := kroneckerCharAbs_sq_of_isUnit hD ha
    have e3 : ψ ((a * N)⁻¹) * (ψ a * ψ N) = 1 := by
      rw [← map_mul, ← map_mul, ZMod.inv_mul_of_unit _ (ha.mul hN), map_one]
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul (_ * _), map_mul, map_mul, map_mul, map_mul]
    linear_combination (-(ψ (-1) * ψ N * ψ ((a * N)⁻¹)) * e1 +
      ψ (-1) * ψ N * ψ ((a * N)⁻¹) * e2 - ψ (-1) * ψ a * e3) * gaussSum ψ ZMod.stdAddChar
  · rw [twistVmap, ite_eq_right ha, MulChar.map_nonunit ψ (fun h => ha (by simpa using h.neg))]
    ring


end Char

/-! ### The twist as a sum of slashes, and the main computation -/

theorem coe_twist_eq_sum_slash {M N L : ℕ} [NeZero M] {k : ℤ} (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.twist Φ hNL hML f) =
      (M : ℂ)⁻¹ • ∑ a : ZMod M, ZMod.dft Φ a • (⇑f ∣[k] upperRightHom ((a.val : ℝ) / M)) := by
  ext τ
  simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ModularForm.slash_upperRightHom_apply]

/-- **`W_{q²}` on the twist by a primitive quadratic character**: for `F = g ⊗ ψ_D` (level
`q_g |D|²`, `ψ_D` primitive) and `W = !![q², y; q_g q², q² w]`,
`F ∣[k] W = (q^{k-2} ψ(y q_g)) • F`. -/
theorem twist_slash_atkinLehnerGL (g : HolomorphicNewform) {D : ℤ} (hD : IsFundamental D)
    [NeZero D.natAbs] (hprim : (kroneckerCharAbs D hD).IsPrimitive) {y w : ℤ}
    (h : (D.natAbs : ℤ) ^ 2 * w - g.q * y = 1) :
    ⇑(CuspForm.twist (kroneckerCharAbs D hD) (dvd_mul_mul_self_left g.q D.natAbs)
        (dvd_mul_mul_self_right g.q D.natAbs) (toNewform g).toCuspForm) ∣[(g.k : ℤ)]
        atkinLehnerGL (Nat.mul_pos (NeZero.pos D.natAbs) (NeZero.pos D.natAbs))
          (isAtkinLehnerMatrix_twistALMatrix h) =
      ((D.natAbs : ℂ) ^ ((g.k : ℤ) - 2) *
          kroneckerCharAbs D hD ((y : ZMod D.natAbs) * g.q)) •
        ⇑(CuspForm.twist (kroneckerCharAbs D hD) (dvd_mul_mul_self_left g.q D.natAbs)
          (dvd_mul_mul_self_right g.q D.natAbs) (toNewform g).toCuspForm) := by
  set q := D.natAbs with hqdef
  set ψ := kroneckerCharAbs D hD
  have hq : 0 < q := NeZero.pos q
  set k : ℤ := (g.k : ℤ)
  set C : ℂ := (q : ℂ) ^ (k - 2) * ψ ((y : ZMod q) * g.q)
  have hyN : (y : ZMod q) * g.q = -1 := by
    have := congrArg (Int.cast : ℤ → ZMod q) h
    push_cast [ZMod.natCast_self] at this
    linear_combination -this
  have hF : ∀ γ ∈ Gamma0 g.q, (⇑g.f : ℍ → ℂ) ∣[k] mapGL ℝ γ = ⇑g.f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn g.f _ (Subgroup.mem_map_of_mem _ hγ)
  have hf : (⇑(toNewform g).toCuspForm : ℍ → ℂ) = ⇑g.f := rfl
  set W := atkinLehnerGL (Nat.mul_pos (NeZero.pos D.natAbs) (NeZero.pos D.natAbs))
    (isAtkinLehnerMatrix_twistALMatrix h)
  set X : ZMod q → ℍ → ℂ := fun a => ⇑g.f ∣[k] upperRightHom ((a.val : ℝ) / q)
  -- the termwise identity
  have hterm : ∀ a : ZMod q, ZMod.dft (⇑ψ) a • (⇑g.f ∣[k] (upperRightHom ((a.val : ℝ) / q) * W)) =
      C • (ZMod.dft (⇑ψ) (twistVmap q g.q y a) • X (twistVmap q g.q y a)) := by
    intro a
    rw [dft_kroneckerCharAbs_twistVmap hD hprim hyN a]
    by_cases ha : IsUnit a
    · have hdvd : (q : ℤ) ∣ y + (a.val : ℕ) * q * w -
          (q + (a.val : ℕ) * g.q) * ((twistVmap q g.q y a).val : ℕ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        linear_combination intCast_sub_mul_twistVmap hyN ha
      obtain ⟨b, hb⟩ := hdvd
      rw [slash_upperRightHom_mul_atkinLehnerGL hq h hb.symm _ hF]
      simp only [X, smul_smul, C]
      congr 1
      ring
    · have h0 : ψ (-a) = 0 := MulChar.map_nonunit ψ (fun h => ha (by simpa using h.neg))
      rw [hprim.fourierTransform_eq_inv_mul_gaussSum, kroneckerCharAbs_inv]
      have e : twistVmap q g.q y a = a := by rw [twistVmap, ite_eq_right ha]
      rw [e, h0]
      simp
  rw [coe_twist_eq_sum_slash, hf, ModularForm.smul_slash_of_det_pos k
    (val_det_atkinLehnerGL_pos _ _), SlashAction.sum_slash]
  have hsum : ∑ a : ZMod q, (ZMod.dft (⇑ψ) a • (⇑g.f ∣[k] upperRightHom ((a.val : ℝ) / q)))
      ∣[k] W = C • ∑ a : ZMod q, ZMod.dft (⇑ψ) a • X a := by
    rw [Finset.smul_sum]
    calc ∑ a : ZMod q, (ZMod.dft (⇑ψ) a • (⇑g.f ∣[k] upperRightHom ((a.val : ℝ) / q))) ∣[k] W
        = ∑ a : ZMod q, C • (ZMod.dft (⇑ψ) (twistVmap q g.q y a) •
            X (twistVmap q g.q y a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ModularForm.smul_slash_of_det_pos k (val_det_atkinLehnerGL_pos _ _),
            ← SlashAction.slash_mul]
          exact hterm a
      _ = ∑ a : ZMod q, C • (ZMod.dft (⇑ψ) a • X a) :=
          Equiv.sum_comp (Function.Involutive.toPerm _ (twistVmap_involutive hyN))
            (fun a => C • (ZMod.dft (⇑ψ) a • X a))
  rw [hsum, smul_comm]


end AnalyticRankExpDecay

end
