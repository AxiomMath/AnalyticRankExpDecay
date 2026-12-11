/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/ModularForms/JacobiTheta/LatticeTheta.lean`.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Covolume

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic

public import AnalyticRankExpDecay.ModularForms.JacobiTheta.CosineTheta

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The real lattice theta function

For `α > 0` and `z ∈ ℍ`, the lattice theta function is
`Θ(α, z) = ∑_{(m, n) ∈ ℤ²} exp(-π α |m z + n|² / Im z)`, the theta function of the
unit-covolume lattice `Λ_z = (Im z)^{-1/2} (ℤ z + ℤ)`. This file proves that it is
`SL(2, ℤ)`-invariant in `z`, satisfies the inversion `Θ(α⁻¹, z) = α Θ(α, z)` (Poisson summation
on `Λ_z`, whose dual lattice is `i Λ_z`), expands it in the cosine theta function of
`AnalyticRankExpDecay.ModularForms.JacobiTheta.CosineTheta` (Poisson summation in `n`), and shows that it is
smooth in `(α, Re z, Im z)` on `α > 0`.

## Main results

- `Real.latticeTheta`: the lattice theta function `Θ(α, z)`.
- `Real.latticeTheta_smul`: `Θ(α, γ z) = Θ(α, z)` for `γ ∈ SL(2, ℤ)`.
- `Real.latticeTheta_inv`: `Θ(α⁻¹, z) = α Θ(α, z)`.
- `Real.latticeTheta_eq_tsum_jacobiTheta₂Cos`, `Real.latticeTheta_eq_add_tsum_nat`: the expansion
  `Θ(α, z) = √(Im z / α) ∑_{n ∈ ℤ} e^{-α π Im z n²} ϑ(Im z / α; n Re z)`.
- `Real.contDiffOn_latticeTheta`, `Real.contDiffOn_latticeTheta_fst`: smoothness.
- `UpperHalfPlane.toUnitLattice`, `UpperHalfPlane.covolume_toUnitLattice`,
  `UpperHalfPlane.dual_toUnitLattice`: the lattice `Λ_z`, of covolume one, and its dual.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set Topology

open scoped ContDiff MatrixGroups Modular Pointwise Real UpperHalfPlane

/-! ### Multiplication by $i$ as a linear isometry -/

namespace Complex

/-- Multiplication by $i$ as a real linear isometry equivalence of $\mathbb{C}$. -/
def mulIIsometry : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.I * z
  invFun z := -Complex.I * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  norm_map' z := by simp

@[simp]
theorem mulIIsometry_apply (z : ℂ) : mulIIsometry z = Complex.I * z := rfl

end Complex

/-! ### The unit-covolume lattice -/

namespace UpperHalfPlane

/-- Unit-covolume lattice $\Lambda_z = (\mathrm{Im}\, z)^{-1/2}(\mathbb{Z} z + \mathbb{Z})$. -/
def toUnitLattice (z : ℍ) : Submodule ℤ ℂ :=
  (Real.sqrt z.im)⁻¹ • z.periodPair.lattice

/-- Definitional unfolding of `UpperHalfPlane.toUnitLattice`. -/
lemma toUnitLattice_def (z : ℍ) :
    z.toUnitLattice = (Real.sqrt z.im)⁻¹ • z.periodPair.lattice := rfl

lemma mem_toUnitLattice_iff (z : ℍ) {w : ℂ} :
    w ∈ z.toUnitLattice ↔
      ∃ m n : ℤ, w = ((Real.sqrt z.im)⁻¹ : ℝ) • ((m : ℂ) * (z : ℂ) + n) := by
  rw [toUnitLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx; exact ⟨m, n, by simp⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m : ℂ) * (z : ℂ) + n, intCast_mul_add_intCast_mem_lattice_periodPair z m n, rfl⟩

/-- $\mathbb{Z}$-linear isomorphism $\mathbb{Z} \times \mathbb{Z} \simeq \Lambda_z$. -/
def toUnitLatticeEquiv (z : ℍ) : (ℤ × ℤ) ≃ₗ[ℤ] z.toUnitLattice :=
  have hc : (Real.sqrt z.im)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)
  z.periodPair.latticeEquivProd.symm.trans
    ((z.periodPair.lattice.equivMapOfInjective
      (DistribSMul.toLinearMap ℤ ℂ (Real.sqrt z.im)⁻¹) (smul_right_injective ℂ hc)).trans
      (LinearEquiv.ofEq _ _ rfl))

@[simp]
lemma coe_toUnitLatticeEquiv_apply (z : ℍ) (p : ℤ × ℤ) :
    (z.toUnitLatticeEquiv p : ℂ) = (Real.sqrt z.im)⁻¹ • ((p.1 : ℂ) * (z : ℂ) + p.2) := by
  dsimp [toUnitLatticeEquiv]
  change (Real.sqrt z.im)⁻¹ • (z.periodPair.latticeEquivProd.symm p : ℂ) = _
  rw [z.periodPair.latticeEquiv_symm_apply]; simp [Complex.real_smul]; ring

/-- The unit-covolume lattice $\Lambda_z$ is discrete in $\mathbb{C}$. -/
instance instDiscreteTopologyToUnitLattice (z : ℍ) : DiscreteTopology z.toUnitLattice :=
  have : NeZero (Real.sqrt z.im)⁻¹ := ⟨inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)⟩
  inferInstanceAs (DiscreteTopology ((Real.sqrt z.im)⁻¹ • z.periodPair.lattice : Submodule ℤ ℂ))

/-- The unit-covolume lattice $\Lambda_z$ is a full $\mathbb{Z}$-lattice in $\mathbb{C}$. -/
instance instIsZLatticeToUnitLattice (z : ℍ) : IsZLattice ℝ z.toUnitLattice where
  span_top := by
    have : NeZero (Real.sqrt z.im)⁻¹ := ⟨inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)⟩
    change Submodule.span ℝ
      (((Real.sqrt z.im)⁻¹ • z.periodPair.lattice : Submodule ℤ ℂ) : Set ℂ) = ⊤
    exact IsZLattice.span_top

/-- The period lattice $\mathbb{Z} z + \mathbb{Z}$ has covolume $\mathrm{Im}\, z$. -/
@[simp]
theorem covolume_periodPair_lattice (z : ℍ) : ZLattice.covolume z.periodPair.lattice = z.im := by
  have hsq : ZLattice.covolume z.periodPair.lattice ^ 2 = z.im ^ 2 := by
    conv_lhs => rw [z.periodPair.lattice_eq_span_range_basis]
    rw [ZLattice.covolume_span_sq_eq_det_gram, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, PeriodPair.basis_zero, PeriodPair.basis_one,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Complex.inner, map_one,
      one_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, mul_one, Complex.one_re]
    ring
  exact (pow_left_inj₀ (ZLattice.covolume_pos z.periodPair.lattice volume).le
    z.im_pos.le two_ne_zero).mp hsq

/-- The normalized lattice $\Lambda_z$ has covolume $1$. -/
@[simp]
theorem covolume_toUnitLattice (z : ℍ) : ZLattice.covolume z.toUnitLattice = 1 := by
  rw [toUnitLattice_def, ZLattice.covolume_smul z.periodPair.lattice volume,
    covolume_periodPair_lattice, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), inv_pow, Real.sq_sqrt z.im_pos.le]
  exact inv_mul_cancel₀ z.im_ne_zero

private lemma complex_inner_eq (x y : ℂ) : inner ℝ x y = x.re * y.re + x.im * y.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- The dual lattice of $\Lambda_z$ is $\Lambda_z^\vee = i \Lambda_z$. -/
theorem dual_toUnitLattice (z : ℍ) :
    ZLattice.dual z.toUnitLattice =
      ZLattice.comap ℝ z.toUnitLattice Complex.mulIIsometry.toLinearEquiv.toLinearMap := by
  have hy : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
  ext x
  simp only [ZLattice.mem_dual, ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Complex.mulIIsometry_apply]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ :=
      hx ((Real.sqrt z.im)⁻¹ • (1 : ℂ)) ((mem_toUnitLattice_iff z).mpr ⟨0, 1, by simp⟩)
    obtain ⟨b, hb⟩ :=
      hx ((Real.sqrt z.im)⁻¹ • (z : ℂ)) ((mem_toUnitLattice_iff z).mpr ⟨1, 0, by simp⟩)
    simp only [complex_inner_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul]
      at ha hb
    have hare : x.re = a * Real.sqrt z.im := by
      have h := congrArg (· * Real.sqrt z.im) ha; field_simp [hy.ne'] at h; linarith
    have hxb : x.re * z.re + x.im * z.im = b * Real.sqrt z.im := by
      have h := congrArg (· * Real.sqrt z.im) hb
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
      field_simp [hy.ne'] at h; linarith
    have haim : x.im = (b - a * z.re) / Real.sqrt z.im := (eq_div_iff hy.ne').mpr
      (mul_right_cancel₀ hy.ne' (by
        linear_combination hxb - z.re * hare + x.im * (Real.mul_self_sqrt z.im_pos.le)))
    refine (mem_toUnitLattice_iff z).mpr ⟨a, -b, ?_⟩
    have hre_rhs : ((Real.sqrt z.im)⁻¹ • ((a : ℂ) * (z : ℂ) + ((-b : ℤ) : ℂ))).re =
        (Real.sqrt z.im)⁻¹ * ((a : ℝ) * z.re - (b : ℝ)) := by
      simp [Complex.real_smul, sub_eq_add_neg]; ring
    have him_rhs : ((Real.sqrt z.im)⁻¹ • ((a : ℂ) * (z : ℂ) + ((-b : ℤ) : ℂ))).im =
        (Real.sqrt z.im)⁻¹ * ((a : ℝ) * z.im) := by simp [Complex.real_smul]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hre_rhs, haim]
      field_simp [hy.ne']; ring
    · rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, him_rhs, hare]
      field_simp [hy.ne']; rw [Real.sq_sqrt z.im_pos.le]
  · intro hx y hyL
    obtain ⟨m, n, hmn⟩ := (mem_toUnitLattice_iff z).mp hx
    obtain ⟨p, q, hpq⟩ := (mem_toUnitLattice_iff z).mp hyL
    have hx' : x = -Complex.I * ((Real.sqrt z.im)⁻¹ • ((m : ℂ) * (z : ℂ) + n)) := by
      simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using
        congrArg (-Complex.I * ·) hmn
    refine ⟨m * q - n * p, ?_⟩
    rw [hx', hpq, complex_inner_eq]
    simp only [Complex.real_smul, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_sub]
    push_cast; field_simp [hy.ne']; rw [Real.sq_sqrt z.im_pos.le]; ring

end UpperHalfPlane

/-! ### The lattice theta function: symmetries, inversion and Montgomery's expansion -/

namespace Real

/-- The real lattice theta function
$\theta(\alpha; z) = \sum_{(m, n) \in \mathbb{Z}^2} e^{-\pi \alpha |m z + n|^2 / \mathrm{Im}\, z}$
for $\alpha \in \mathbb{R}$ and $z \in \mathbb{H}$. -/
def latticeTheta (α : ℝ) (z : ℍ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))

/-- Definitional unfolding of `Real.latticeTheta`. -/
lemma latticeTheta_def (α : ℝ) (z : ℍ) :
    latticeTheta α z =
      ∑' p : ℤ × ℤ, Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := rfl

private lemma norm_toUnitLatticeEquiv_sq (z : ℍ) (p : ℤ × ℤ) :
    ‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 = ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im := by
  rw [UpperHalfPlane.coe_toUnitLatticeEquiv_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), mul_pow, inv_pow,
    Real.sq_sqrt z.im_pos.le, inv_mul_eq_div]

private lemma cexp_thetaSeries_toUnitLattice {α : ℝ} (hα : 0 < α) (z : ℍ) (p : ℤ × ℤ) :
    Complex.exp (Real.pi * Complex.I * (‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 : ℝ) *
        (⟨Complex.I * α, by simpa using hα⟩ : ℍ)) =
      (Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) : ℂ) := by
  rw [norm_toUnitLatticeEquiv_sq, UpperHalfPlane.coe_mk, show (Real.pi : ℂ) * Complex.I *
      (((‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im : ℝ) : ℂ)) * (Complex.I * (α : ℂ)) =
      ((-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.ofReal_exp]

/-- Summability of the defining series of `Real.latticeTheta α z` for $\alpha > 0$. -/
theorem summable_latticeTheta_term {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  have hs :=
    (ZLattice.summable_thetaSeries z.toUnitLattice ⟨Complex.I * α, by simpa using hα⟩).norm
  rw [← (z.toUnitLatticeEquiv).toEquiv.summable_iff] at hs
  refine hs.congr fun p ↦ ?_
  change ‖Complex.exp (Real.pi * Complex.I * (‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 : ℝ) *
    (⟨Complex.I * α, by simpa using hα⟩ : ℍ))‖ = _
  rw [cexp_thetaSeries_toUnitLattice hα z p, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Nonnegativity of `Real.latticeTheta α z` for all real $\alpha$ and $z \in \mathbb{H}$. -/
theorem latticeTheta_nonneg (α : ℝ) (z : ℍ) : 0 ≤ latticeTheta α z :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Lower bound $\theta(\alpha; z) \ge 1$ for $\alpha > 0$ (from the $(0, 0)$ term). -/
theorem one_le_latticeTheta {α : ℝ} (hα : 0 < α) (z : ℍ) : 1 ≤ latticeTheta α z := by
  rw [latticeTheta_def]
  simpa using (summable_latticeTheta_term hα z).le_tsum (0, 0) fun _ _ ↦ (Real.exp_pos _).le

/-- The identity $(\theta(\alpha; z) : \mathbb{C}) = \Theta_{\Lambda_z}(i \alpha)$ for
$\alpha > 0$. -/
theorem ofReal_latticeTheta {α : ℝ} (hα : 0 < α) (z : ℍ) :
    (latticeTheta α z : ℂ) =
      ZLattice.thetaSeries z.toUnitLattice ⟨Complex.I * α, by simpa using hα⟩ := by
  rw [ZLattice.thetaSeries_apply, ← (z.toUnitLatticeEquiv).toEquiv.tsum_eq,
    latticeTheta_def, Complex.ofReal_tsum]
  exact tsum_congr fun p ↦ (cexp_thetaSeries_toUnitLattice hα z p).symm

/-- Modular invariance $\theta(\alpha; \gamma \cdot z) = \theta(\alpha; z)$. -/
theorem latticeTheta_smul (α : ℝ) (g : SL(2, ℤ)) (z : ℍ) :
    latticeTheta α (g • z) = latticeTheta α z := by
  let eℤ : (ℤ × ℤ) ≃ (ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm.trans
    ((Matrix.toLinearEquivRight'OfInv (M := ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (g : Matrix (Fin 2) (Fin 2) ℤ)) (by simp [Matrix.adjugate_mul])
      (by simp [Matrix.mul_adjugate])).toEquiv.trans (finTwoArrowEquiv ℤ))
  rw [latticeTheta_def, latticeTheta_def]; conv_rhs => rw [← eℤ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hp' : (p.1 : ℂ) * ↑(g • z) + p.2 =
      (((eℤ p).1 : ℂ) * (z : ℂ) + (eℤ p).2) / UpperHalfPlane.denom g z := by
    simpa [eℤ, finTwoArrowEquiv] using UpperHalfPlane.intCast_mul_smul_add_intCast g z ![p.1, p.2]
  rw [hp', norm_div, div_pow, ModularGroup.im_smul_eq_div_normSq g z, Complex.normSq_eq_norm_sq]
  congr 2; field_simp [norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero g z), z.im_ne_zero]

/-- Fourier inversion $\theta(\alpha^{-1}; z) = \alpha\,\theta(\alpha; z)$ for $\alpha > 0$. -/
theorem latticeTheta_inv {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α⁻¹ z = α * latticeTheta α z := by
  apply Complex.ofReal_injective
  let τ : ℍ := ⟨Complex.I * α, by simpa using hα⟩
  have hS : ModularGroup.S • τ = ⟨Complex.I * α⁻¹, by simpa using inv_pos.mpr hα⟩ := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
      UpperHalfPlane.coe_mk]
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hα.ne']
    ring_nf; simp [Complex.I_sq]
  have hk : Module.finrank ℝ ℂ = 2 * 1 := by simp [Complex.finrank_real_complex]
  have hinv := ZLattice.thetaSeries_S_smul z.toUnitLattice hk τ
  rw [hS, UpperHalfPlane.covolume_toUnitLattice, UpperHalfPlane.dual_toUnitLattice,
    ZLattice.thetaSeries_comap, ← ofReal_latticeTheta (inv_pos.mpr hα) z,
    ← ofReal_latticeTheta hα z,
    show ((1 : ℝ) : ℂ)⁻¹ * ((-Complex.I) ^ 1 * (τ : ℂ) ^ 1) = (α : ℂ) by
      simp [τ, ← mul_assoc, Complex.I_mul_I]] at hinv
  simpa [Complex.ofReal_mul] using hinv

/-- Summability of the Montgomery--Jacobi expansion series ($\alpha > 0$). -/
theorem summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) := by
  have hyα : 0 < z.im / α := div_pos z.im_pos hα
  refine ((Real.summable_exp_neg_pi_mul_sq_int (mul_pos hα z.im_pos)).mul_right
    (Real.jacobiTheta₃ (z.im / α))).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.jacobiTheta₂Cos_nonneg hyα _),
    show -α * Real.pi * z.im * (n : ℝ) ^ 2 = -Real.pi * (n : ℝ) ^ 2 * (α * z.im) by ring]
  exact mul_le_mul_of_nonneg_left (Real.jacobiTheta₂Cos_le_jacobiTheta₃ hyα _) (Real.exp_pos _).le

/-- Montgomery's Jacobi-theta expansion of `Real.latticeTheta` ($\alpha > 0$). -/
theorem latticeTheta_eq_tsum_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α z =
      Real.sqrt (z.im / α) *
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) := by
  have hyα : 0 < z.im / α := div_pos z.im_pos hα
  have hprod := (summable_latticeTheta_term hα z).tsum_prod' fun n ↦
    (summable_latticeTheta_term hα z).comp_injective fun m₁ m₂ h ↦ by simpa using h
  rw [latticeTheta_def, hprod, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hterm : (fun m : ℤ ↦ Real.exp (-Real.pi * α * (‖(n : ℂ) * (z : ℂ) + m‖ ^ 2 / z.im))) =
      fun m : ℤ ↦ Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((m : ℝ) - (-(n : ℝ) * z.re)) ^ 2 / (z.im / α)) := by
    ext m; rw [← Real.exp_add]; congr 1
    have hnorm : ‖(n : ℂ) * (z : ℂ) + m‖ ^ 2 =
        ((n : ℝ) * z.re + m) ^ 2 + ((n : ℝ) * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnorm]; field_simp [hα.ne', z.im_ne_zero]; ring
  rw [hterm, tsum_mul_left]
  have hmul := congrArg (Real.sqrt (z.im / α) * ·)
    (show Real.jacobiTheta₂Cos (z.im / α) (-(n : ℝ) * z.re) =
      Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) by simp [neg_mul])
  rw [Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum hyα (-(n : ℝ) * z.re), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hyα), one_mul] at hmul
  rw [hmul]; ring

/-- Unilateral cosine-series form of Montgomery's expansion:
$\theta(\alpha; z) = \sqrt{\frac{y}{\alpha}}\,\vartheta\!\left(\frac{y}{\alpha}; 0\right)
+ 2\sqrt{\frac{y}{\alpha}}\sum_{n = 0}^{\infty} e^{-\alpha\pi y (n+1)^2}
\vartheta\!\left(\frac{y}{\alpha}; (n+1) x\right)$. -/
theorem latticeTheta_eq_add_tsum_nat {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α z =
      Real.sqrt (z.im / α) * Real.jacobiTheta₂Cos (z.im / α) 0 +
        2 * Real.sqrt (z.im / α) *
          ∑' n : ℕ, Real.exp (-α * Real.pi * z.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) (((n + 1 : ℕ) : ℝ) * z.re) := by
  rw [latticeTheta_eq_tsum_jacobiTheta₂Cos hα z]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun n : ℤ ↦
    Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re))
    (fun n ↦ by simp only [Int.cast_neg, neg_sq, neg_mul, Real.jacobiTheta₂Cos_neg_right])
    (summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos hα z)
  have hnat : ∑' n : ℕ+, Real.exp (-α * Real.pi * z.im * ((n : ℤ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (z.im / α) (((n : ℤ) : ℝ) * z.re) =
      ∑' k : ℕ, Real.exp (-α * Real.pi * z.im * ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) (((k + 1 : ℕ) : ℝ) * z.re) := by
    simpa only [Int.cast_natCast] using tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
      Real.exp (-α * Real.pi * z.im * (k : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) ((k : ℝ) * z.re))
  rw [hsplit, hnat, two_smul, ← two_mul]; simp; ring

/-! ### Smoothness and termwise partial derivatives -/

/-- Weighted polynomial-Gaussian summability on $\mathbb{Z} \times \mathbb{Z}$ for
powers of $|m z + n|^2 / \mathrm{Im}\, z$. -/
theorem summable_latticeTheta_norm_sq_div_im_pow_mul_exp (k : ℕ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) ^ k *
        Real.exp (-Real.pi * r * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  let c : ℝ := Real.pi * (r / 2)
  have hc : 0 < c := by positivity
  let C : ℝ := (Nat.factorial k : ℝ) / c ^ k
  refine ((summable_latticeTheta_term (half_pos hr) z).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ ?_
  let u : ℝ := ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im
  have hbound : u ^ k ≤ C * Real.exp (c * u) := by
    calc u ^ k = C * ((c * u) ^ k / (Nat.factorial k : ℝ)) := by
          dsimp [C, c]; rw [mul_pow]
          field_simp [Real.pi_ne_zero, hr.ne', (Nat.factorial_pos k).ne']; ring
      _ ≤ C * Real.exp (c * u) := mul_le_mul_of_nonneg_left
          (Real.pow_div_factorial_le_exp (c * u) (by positivity) k) (by positivity)
  exact (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [c]; ring)

private lemma norm_sq_div_im_eq (p : ℤ × ℤ) (x y : ℝ) :
    ‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y =
      ((p.1 : ℝ) * x + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y := by
  have hnorm : ‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 =
      ((p.1 : ℝ) * x + p.2) ^ 2 + ((p.1 : ℝ) * y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hnorm]; by_cases hy : y = 0 <;> [simp [hy]; field_simp [hy]]

private lemma summable_sq_add_sq_add_one_pow_mul_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun p : ℤ × ℤ ↦
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ k *
        Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  have hs : ∀ p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ k * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ j *
          Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := fun p ↦ by
    rw [add_pow, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring
  simp_rw [hs]
  refine summable_sum fun j _ ↦ Summable.mul_left _ ?_
  refine (summable_latticeTheta_norm_sq_div_im_pow_mul_exp j
    (div_pos hc Real.pi_pos) UpperHalfPlane.I).congr fun p ↦ ?_
  rw [show ‖(p.1 : ℂ) * (UpperHalfPlane.I : ℂ) + p.2‖ ^ 2 / UpperHalfPlane.I.im =
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 by
    simpa [UpperHalfPlane.coe_I] using (norm_sq_div_im_eq p 0 1).trans (by ring),
    show -Real.pi * (c / Real.pi) = -c by field_simp [Real.pi_ne_zero]]

private lemma norm_iteratedFDeriv_eq_zero_of_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] {c q : E} (b : ContDiffBump c)
    (hq : b.rOut < dist q c) (m : ℕ) {φ : E → ℝ} (hφ : ∀ x, b x = 0 → φ x = 0) :
    ‖iteratedFDeriv ℝ m φ q‖ = 0 := by
  have hzero : φ =ᶠ[𝓝 q] 0 := by
    have hop : IsOpen {t : E | b.rOut < dist t c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [hop.mem_nhds hq] with t ht
    exact hφ t (b.zero_of_le_dist (le_of_lt ht))
  rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds]; rcases m with _ | m <;> simp

private lemma exists_bound_iteratedFDeriv_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : E)
    (r : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ closedBall c r, ‖iteratedFDeriv ℝ k φ q‖ ≤ C := by
  have hcont : Continuous fun q : E ↦ ‖iteratedFDeriv ℝ k φ q‖ :=
    (hφ.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall c r).bddAbove_image hcont.continuousOn
  exact ⟨max C₀ 0, le_max_right _ _, fun q hq ↦ (hC₀ ⟨q, hq, rfl⟩).trans (le_max_left _ _)⟩

private lemma norm_iteratedFDeriv_three_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₁ φ₂ φ₃ : E → ℝ} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂)
    (h₃ : ContDiff ℝ ∞ φ₃) {q : E} {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hM₁ : ‖iteratedFDeriv ℝ j φ₁ q‖ ≤ M) (hM₂ : ‖iteratedFDeriv ℝ j φ₂ q‖ ≤ M)
    (hM₃ : ‖iteratedFDeriv ℝ j φ₃ q‖ ≤ M) (a b : ℝ) :
    ‖iteratedFDeriv ℝ j (fun x ↦ a ^ 2 * φ₁ x + (a * b) * φ₂ x + b ^ 2 * φ₃ x) q‖ ≤
      2 * (a ^ 2 + b ^ 2 + 1) * M := by
  have hj : ((j : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsm (c : ℝ) {φ : E → ℝ} (h : ContDiff ℝ ∞ φ) : ContDiffAt ℝ j (fun x ↦ c • φ x) q :=
    (h.const_smul c).contDiffAt.of_le hj
  have h23 : ContDiffAt ℝ j ((fun x ↦ (a * b) • φ₂ x) + fun x ↦ b ^ 2 • φ₃ x) q :=
    (hsm _ h₂).add (hsm _ h₃)
  have hfun : (fun x ↦ a ^ 2 * φ₁ x + (a * b) * φ₂ x + b ^ 2 * φ₃ x) =
      (fun x ↦ a ^ 2 • φ₁ x) + ((fun x ↦ (a * b) • φ₂ x) + fun x ↦ b ^ 2 • φ₃ x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [hfun, iteratedFDeriv_add_apply (hsm _ h₁) h23,
    iteratedFDeriv_add_apply (hsm _ h₂) (hsm _ h₃)]
  have hn1 := norm_add_le (iteratedFDeriv ℝ j (fun x ↦ a ^ 2 • φ₁ x) q)
    (iteratedFDeriv ℝ j (fun x ↦ (a * b) • φ₂ x) q +
      iteratedFDeriv ℝ j (fun x ↦ b ^ 2 • φ₃ x) q)
  have hn2 := norm_add_le (iteratedFDeriv ℝ j (fun x ↦ (a * b) • φ₂ x) q)
    (iteratedFDeriv ℝ j (fun x ↦ b ^ 2 • φ₃ x) q)
  refine (hn1.trans (add_le_add_right hn2 _)).trans ?_
  change ‖iteratedFDeriv ℝ j (a ^ 2 • φ₁) q‖ +
      (‖iteratedFDeriv ℝ j ((a * b) • φ₂) q‖ + ‖iteratedFDeriv ℝ j (b ^ 2 • φ₃) q‖) ≤ _
  rw [iteratedFDeriv_const_smul_apply (h₁.contDiffAt.of_le hj),
    iteratedFDeriv_const_smul_apply (h₂.contDiffAt.of_le hj),
    iteratedFDeriv_const_smul_apply (h₃.contDiffAt.of_le hj),
    norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sq, abs_sq]
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  nlinarith [mul_le_mul_of_nonneg_left hM₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left hM₂ (abs_nonneg (a * b)),
    mul_le_mul_of_nonneg_left hM₃ (sq_nonneg b)]

private lemma latticeTheta_quad_lower_bound {Xmax y₀ x y : ℝ} (hy₀ : 0 < y₀) (hx : |x| ≤ Xmax)
    (hy_lo : 3 * y₀ / 4 ≤ y) (hy_hi : y ≤ 5 * y₀ / 4) (m n : ℝ) :
    min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1))) * (m ^ 2 + n ^ 2) ≤
      (m * x + n) ^ 2 / y + m ^ 2 * y := by
  let c' : ℝ := min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1)))
  have hy_pos : 0 < y := by linarith
  have hX_nn : 0 ≤ Xmax := (abs_nonneg x).trans hx
  have hc' : 0 ≤ c' := by positivity
  have hn_sq : n ^ 2 ≤ 2 * (m * x + n) ^ 2 + 2 * Xmax ^ 2 * m ^ 2 := by
    have hx_sq : x ^ 2 ≤ Xmax ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
    nlinarith [sq_nonneg (2 * (m * x) + n), mul_le_mul_of_nonneg_right hx_sq (sq_nonneg m)]
  have hc1 : 2 * c' ≤ 4 / (5 * y₀) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_eq (by ring)
  have hc2 : c' * (2 * Xmax ^ 2 + 1) ≤ 3 * y₀ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : (2 * Xmax ^ 2 + 1 : ℝ) ≠ 0)])
  have hinv_lo : 4 / (5 * y₀) ≤ y⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hy_pos, inv_div]; linarith
  have hstep1 : c' * (m ^ 2 + n ^ 2) ≤
      (2 * c') * (m * x + n) ^ 2 + (c' * (2 * Xmax ^ 2 + 1)) * m ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hn_sq (m ^ 2)) hc'
    linarith
  have hstep2 : (2 * c') * (m * x + n) ^ 2 + (c' * (2 * Xmax ^ 2 + 1)) * m ^ 2 ≤
      y⁻¹ * (m * x + n) ^ 2 + y * m ^ 2 := add_le_add
    (mul_le_mul_of_nonneg_right (hc1.trans hinv_lo) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hc2.trans hy_lo) (sq_nonneg _))
  exact (hstep1.trans hstep2).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Joint $C^\infty$ smoothness of $(\alpha, x, y) \mapsto \theta(\alpha; x + i y)$ on
$(0, \infty) \times \mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_latticeTheta :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦
        latticeTheta q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)))
      (Ioi 0 ×ˢ univ ×ˢ Ioi 0) := by
  rintro ⟨α₀, x₀, y₀⟩ hmem
  have hα₀ : 0 < α₀ := hmem.1
  have hy₀ : 0 < y₀ := hmem.2.2
  refine ContDiffAt.contDiffWithinAt ?_
  let r : ℝ := min (α₀ / 4) (y₀ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let c : ℝ × ℝ × ℝ := (α₀, x₀, y₀)
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let b₃ : ContDiffBump y₀ := ⟨y₀ / 4, y₀ / 2, by positivity, by linarith⟩
  let invY : ℝ → ℝ := fun y ↦ b₃ y * y⁻¹
  have hinvY_cd : ContDiff ℝ ∞ invY := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : 0 < y
    · exact b₃.contDiff.contDiffAt.mul ((contDiffAt_inv ℝ hy.ne').of_le le_top)
    · have hdist : b₃.rOut < dist y y₀ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp [b₃]; linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist continuous_const)).mem_nhds hdist] with t ht
      simp [invY, b₃.zero_of_le_dist (le_of_lt (by simpa using ht))]
  have hq3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  let φ₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -Real.pi * q.1 * (q.2.1 ^ 2 * invY q.2.2 + q.2.2)
  let φ₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -2 * Real.pi * q.1 * q.2.1 * invY q.2.2
  let φ₃ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -Real.pi * q.1 * invY q.2.2
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ := (contDiff_const.mul contDiff_fst).mul
    ((((contDiff_fst.comp contDiff_snd).pow 2).mul (hinvY_cd.comp hq3)).add hq3)
  have hφ₂_cd : ContDiff ℝ ∞ φ₂ := ((contDiff_const.mul contDiff_fst).mul
    (contDiff_fst.comp contDiff_snd)).mul (hinvY_cd.comp hq3)
  have hφ₃_cd : ContDiff ℝ ∞ φ₃ := (contDiff_const.mul contDiff_fst).mul (hinvY_cd.comp hq3)
  let f : ℤ × ℤ → (ℝ × ℝ × ℝ) → ℝ := fun p q ↦
    (p.1 : ℝ) ^ 2 * φ₁ q + ((p.1 : ℝ) * p.2) * φ₂ q + (p.2 : ℝ) ^ 2 * φ₃ q
  have hf_cd : ∀ p : ℤ × ℤ, ContDiff ℝ ∞ (f p) := fun p ↦
    ((contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd)).add
      (contDiff_const.mul hφ₃_cd)
  let g : ℤ × ℤ → (ℝ × ℝ × ℝ) → ℝ := fun p q ↦ b q * Real.exp (f p q)
  have hg_cd : ∀ p : ℤ × ℤ, ContDiff ℝ ∞ (g p) := fun p ↦
    b.contDiff.mul ((Real.contDiff_exp.of_le le_top).comp (hf_cd p))
  have hM_ex : ∀ j : ℕ, ∃ M : ℝ, 1 ≤ M ∧ (∀ q ∈ closedBall c r,
      ‖iteratedFDeriv ℝ j φ₁ q‖ ≤ M ∧ ‖iteratedFDeriv ℝ j φ₂ q‖ ≤ M ∧
      ‖iteratedFDeriv ℝ j φ₃ q‖ ≤ M) := fun j ↦ by
    obtain ⟨M₁, -, hM₁⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₁ hφ₁_cd c r j
    obtain ⟨M₂, -, hM₂⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₂ hφ₂_cd c r j
    obtain ⟨M₃, -, hM₃⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₃ hφ₃_cd c r j
    exact ⟨max 1 (max M₁ (max M₂ M₃)), le_max_left _ _, fun q hq ↦
      ⟨(hM₁ q hq).trans (by grind), (hM₂ q hq).trans (by grind), (hM₃ q hq).trans (by grind)⟩⟩
  choose M hM_one hM_all using hM_ex
  have hB_ex : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖iteratedFDeriv ℝ m b q‖ ≤ B := fun m ↦ by
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_iteratedFDeriv_on_closedBall (⇑b) b.contDiff c r m
    refine ⟨B₀, hB₀_nn, fun q ↦ ?_⟩
    by_cases hq : q ∈ closedBall c r
    · exact hB₀ q hq
    · rw [norm_iteratedFDeriv_eq_zero_of_bump b (not_le.mp (mem_closedBall.not.mp hq)) m
        fun _ h ↦ h]; exact hB₀_nn
  choose B hB_nn hB using hB_ex
  let Xmax : ℝ := |x₀| + r + 1
  let c' : ℝ := min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1)))
  let c₀ : ℝ := (3 * Real.pi * α₀ / 4) * c'
  have hc₀ : 0 < c₀ := by positivity
  have hball_bound : ∀ p q, q ∈ closedBall c r →
      f p q ≤ -c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := fun p q hq ↦ by
    have hqd := max_le_iff.mp (mem_closedBall.mp hq)
    have hq1 : |q.1 - α₀| ≤ r := by simpa [Real.dist_eq] using hqd.1
    have hq2 : |q.2.1 - x₀| ≤ r := by simpa [Real.dist_eq] using (max_le_iff.mp hqd.2).1
    have hq3 : |q.2.2 - y₀| ≤ r := by simpa [Real.dist_eq] using (max_le_iff.mp hqd.2).2
    have hx_le : |q.2.1| ≤ Xmax := by linarith [abs_sub_abs_le_abs_sub q.2.1 x₀]
    have hmul := mul_le_mul
      (show 3 * α₀ / 4 ≤ q.1 by linarith [min_le_left (α₀ / 4) (y₀ / 4), (abs_le.mp hq1).1])
      (latticeTheta_quad_lower_bound (x := q.2.1) (y := q.2.2) hy₀ hx_le
        (by linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3).1])
        (by linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3).2]) p.1 p.2)
      (by positivity) (by linarith [min_le_left (α₀ / 4) (y₀ / 4), (abs_le.mp hq1).1])
    have hb₃_one : b₃ q.2.2 = 1 := b₃.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq]; exact hq3.trans (min_le_right _ _)))
    calc f p q = -Real.pi *
          (q.1 * (((p.1 : ℝ) * q.2.1 + p.2) ^ 2 / q.2.2 + (p.1 : ℝ) ^ 2 * q.2.2)) := by
          simp only [f, φ₁, φ₂, φ₃, invY, hb₃_one, one_mul]; ring
      _ ≤ -Real.pi * (3 * α₀ / 4 * (c' * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonpos_left hmul (neg_nonpos.mpr Real.pi_pos.le)
      _ = -c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by simp only [c₀, c']; ring
  let D : ℕ → ℝ := fun i ↦ 2 * (Finset.range (i + 1)).sup' ⟨0, by simp⟩ M
  have hD_one : ∀ i, 1 ≤ D i := fun i ↦ by
    have := (hM_one 0).trans (Finset.le_sup' M (Finset.mem_range.mpr (Nat.zero_lt_succ i)))
    dsimp only [D]; linarith
  have hD_ge : ∀ i j, j ≤ i → 2 * M j ≤ D i := fun i j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) zero_le_two
  let v : ℕ → ℤ × ℤ → ℝ := fun k p ↦ ∑ i ∈ Finset.range (k + 1),
    ((k.choose i : ℝ) * B i * (Nat.factorial (k - i) : ℝ) * D (k - i) ^ (k - i)) *
      (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ (k - i) *
        Real.exp (-c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v k) := fun k _ ↦
    summable_sum fun i _ ↦ (summable_sq_add_sq_add_one_pow_mul_exp (k - i) hc₀).mul_left _
  have hg_bound : ∀ (k : ℕ) (p : ℤ × ℤ) (q : ℝ × ℝ × ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (g p) q‖ ≤ v k p := fun k p q _ ↦ by
    by_cases hq : q ∈ closedBall c r
    · refine (norm_iteratedFDeriv_mul_le (n := k) b.contDiff
        ((Real.contDiff_exp.of_le le_top).comp (hf_cd p)) q (mod_cast le_top)).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      have hcomp : ‖iteratedFDeriv ℝ (k - i) (fun x ↦ Real.exp (f p x)) q‖ ≤
          (Nat.factorial (k - i) : ℝ) * Real.exp (-c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
            (D (k - i) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1)) ^ (k - i) := by
        refine norm_iteratedFDeriv_comp_le (Real.contDiff_exp.of_le le_top) (hf_cd p)
          (WithTop.coe_le_coe.mpr le_top) q (fun j _ ↦ ?_) (fun j hj1 hj_le ↦ ?_)
        · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact hball_bound p q hq
        · refine ((norm_iteratedFDeriv_three_smul_le hφ₁_cd hφ₂_cd hφ₃_cd
              (zero_le_one.trans (hM_one j)) (hM_all j q hq).1 (hM_all j q hq).2.1
              (hM_all j q hq).2.2 p.1 p.2).trans (by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (hD_ge (k - i) j hj_le) (by positivity))).trans
            (le_self_pow₀ (by
              nlinarith [hD_one (k - i), sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)])
              (Nat.ne_of_gt hj1))
      have hle := mul_le_mul_of_nonneg_left
        (mul_le_mul (hB i q) hcomp (norm_nonneg _) (hB_nn i)) (Nat.cast_nonneg (k.choose i))
      rw [← mul_assoc] at hle; exact hle.trans_eq (by rw [mul_pow]; ring)
    · rw [norm_iteratedFDeriv_eq_zero_of_bump b (not_le.mp (mem_closedBall.not.mp hq)) k
        fun _ h ↦ by simp [g, h]]
      exact Finset.sum_nonneg fun i _ ↦ by
        have := zero_le_one.trans (hD_one (k - i)); have := hB_nn i; positivity
  refine (contDiff_tsum hg_cd hv_sum hg_bound).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds c (half_pos hr)] with q hq
  have hq3' : |q.2.2 - y₀| ≤ r / 2 := by
    simpa [Real.dist_eq] using (max_le_iff.mp (max_le_iff.mp (mem_closedBall.mp hq)).2).2
  have him : 0 < ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I).im := by
    simp; linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3').1]
  have hb₃_one : b₃ q.2.2 = 1 := b₃.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
    rw [Real.dist_eq]; dsimp [b₃]; linarith [min_le_right (α₀ / 4) (y₀ / 4)]))
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, latticeTheta_def]
  refine tsum_congr fun p ↦ ?_
  simp only [g, b.one_of_mem_closedBall hq, one_mul, f, φ₁, φ₂, φ₃, invY, hb₃_one]
  rw [show (⟨(q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I, him⟩ : ℍ).im = q.2.2 by simp,
    norm_sq_div_im_eq p q.2.1 q.2.2]; congr 1; ring

/-- Smoothness of $\alpha \mapsto \theta(\alpha; z)$ on $(0, \infty)$ for fixed
$z \in \mathbb{H}$. -/
theorem contDiffOn_latticeTheta_fst (z : ℍ) :
    ContDiffOn ℝ ∞ (fun α : ℝ ↦ latticeTheta α z) (Ioi 0) :=
  (contDiffOn_latticeTheta.comp
    (contDiff_id.prodMk ((contDiff_const (c := z.re)).prodMk
      (contDiff_const (c := z.im)))).contDiffOn
    fun _ hα ↦ ⟨hα, mem_univ _, z.im_pos⟩).congr fun α _ ↦ by
      simp only [Function.comp_apply, id_eq, UpperHalfPlane.re_add_im z,
        UpperHalfPlane.ofComplex_apply]

end Real

end

end
