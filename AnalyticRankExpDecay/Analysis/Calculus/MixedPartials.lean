module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Mixed partial derivatives of smooth functions of two real variables

For `Ψ : ℝ → ℝ → F` that is smooth as an uncurried function on an open set `U ⊆ ℝ × ℝ`, the
partial derivatives `partialFst Ψ`, `partialSnd Ψ` are again smooth on `U` and commute (symmetry of
the second derivative), so the mixed partials `mixed a c Ψ d γ = ∂_d^a ∂_γ^c Ψ(d, γ)` absorb further
partial derivatives. The Faà di Bruno-type estimate `norm_iteratedDeriv_comp_le` bounds the
derivatives of `y ↦ Ψ(u(y), w(y))` by the mixed partials, which is how the detector coefficients are
differentiated in the conductor variable.

## Main definitions

* `partialFst`, `partialSnd`: the partial derivatives in the first and in the second variable.
* `mixed`: `mixed a c Ψ d γ = ∂_d^a ∂_γ^c Ψ(d, γ)`, the `γ`-derivatives taken first.

## Main results

* `contDiffOn_uncurry_iteratedDeriv`: iterated derivatives in the second variable of a jointly
  smooth function are jointly smooth.
* `partialSnd_partialFst_eq`: `∂_γ ∂_d Ψ = ∂_d ∂_γ Ψ` on `U`.
* `mixed_partialFst`, `mixed_partialSnd`: `∂_d^a ∂_γ^c (∂_d Ψ) = ∂_d^{a+1} ∂_γ^c Ψ` and
  `∂_d^a ∂_γ^c (∂_γ Ψ) = ∂_d^a ∂_γ^{c+1} Ψ`.
* `norm_iteratedDeriv_comp_le`: if the derivatives of orders `1, …, m` of `u, w` at `y` are
  bounded by `M`, then `‖∂_y^m Ψ(u(y), w(y))‖ ≤ B_{m,M} max_{a+c ≤ m} ‖∂_d^a ∂_γ^c Ψ(u(y), w(y))‖`.
-/

@[expose] public section

open Set Filter Function

open scoped Topology ContDiff

namespace AnalyticRankExpDecay.MixedPartials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative in the first variable. -/
noncomputable def partialFst (Ψ : ℝ → ℝ → F) (d γ : ℝ) : F := deriv (fun d' => Ψ d' γ) d

/-- The partial derivative in the second variable. -/
noncomputable def partialSnd (Ψ : ℝ → ℝ → F) (d γ : ℝ) : F := deriv (fun γ' => Ψ d γ') γ

/-- `∂_d^a ∂_γ^c Ψ (d, γ)`. -/
noncomputable def mixed (a c : ℕ) (Ψ : ℝ → ℝ → F) (d γ : ℝ) : F :=
  iteratedDeriv a (fun d' => iteratedDeriv c (fun γ' => Ψ d' γ') γ) d

lemma natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma hasDerivAt_snd_of_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → F} {p : E} {y : ℝ} (hG : DifferentiableAt ℝ G (p, y)) :
    HasDerivAt (fun y' => G (p, y')) (fderiv ℝ G (p, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun y' : ℝ => (p, y')) ((0 : E), (1 : ℝ)) y :=
    (hasDerivAt_const y p).prodMk (hasDerivAt_id y)
  exact hG.hasFDerivAt.comp_hasDerivAt y h1

lemma hasDerivAt_fst_of_differentiableAt {G : ℝ × ℝ → F} {d γ : ℝ}
    (hG : DifferentiableAt ℝ G (d, γ)) :
    HasDerivAt (fun d' => G (d', γ)) (fderiv ℝ G (d, γ) (1, 0)) d := by
  have h1 : HasDerivAt (fun d' : ℝ => (d', γ)) ((1 : ℝ), (0 : ℝ)) d :=
    (hasDerivAt_id d).prodMk (hasDerivAt_const d γ)
  exact hG.hasFDerivAt.comp_hasDerivAt d h1

lemma differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → F} {S : Set E} (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) {q : E} (hq : q ∈ S) :
    DifferentiableAt ℝ G q :=
  (hG.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hq)

lemma contDiffOn_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → F} {S : Set E} (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (v : E) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ G q v) S := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hG).2
  exact h.clm_apply contDiffOn_const

/-- The derivative in the last variable of a jointly smooth function is jointly smooth. -/
lemma contDiffOn_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → F} {S : Set (E × ℝ)} (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ => deriv (fun y' => G (q.1, y')) q.2) S := by
  refine (contDiffOn_fderiv_apply hS hG ((0 : E), (1 : ℝ))).congr ?_
  intro q hq
  have hd := differentiableAt_of_contDiffOn hS hG hq
  exact (hasDerivAt_snd_of_differentiableAt (p := q.1) (y := q.2) hd).deriv

/-- Iterated derivatives in the last variable of a jointly smooth function are jointly smooth. -/
theorem contDiffOn_uncurry_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → F} {S : Set (E × ℝ)} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ (uncurry f) S)
    (k : ℕ) : ContDiffOn ℝ ∞ (uncurry fun p y => iteratedDeriv k (f p) y) S := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := contDiffOn_deriv_snd hS ih
    refine h.congr ?_
    intro q _
    simp only [uncurry_apply_pair, iteratedDeriv_succ]
    rfl

lemma contDiffOn_partialSnd {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) : ContDiffOn ℝ ∞ (uncurry (partialSnd Ψ)) U :=
  (contDiffOn_deriv_snd (E := ℝ) hU hΨ).congr (fun _ _ => rfl)

lemma partialFst_eq_fderiv {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    partialFst Ψ d γ = fderiv ℝ (uncurry Ψ) (d, γ) (1, 0) :=
  (hasDerivAt_fst_of_differentiableAt (differentiableAt_of_contDiffOn hU hΨ hp)).deriv

lemma partialSnd_eq_fderiv {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    partialSnd Ψ d γ = fderiv ℝ (uncurry Ψ) (d, γ) (0, 1) :=
  (hasDerivAt_snd_of_differentiableAt (E := ℝ)
    (differentiableAt_of_contDiffOn hU hΨ hp)).deriv

lemma contDiffOn_partialFst {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) : ContDiffOn ℝ ∞ (uncurry (partialFst Ψ)) U := by
  refine (contDiffOn_fderiv_apply hU hΨ ((1 : ℝ), (0 : ℝ))).congr ?_
  intro q hq
  exact partialFst_eq_fderiv hU hΨ (d := q.1) (γ := q.2) hq

lemma eventually_fst_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    ∀ᶠ d' in 𝓝 d, (d', γ) ∈ U :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)

lemma eventually_snd_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    ∀ᶠ γ' in 𝓝 γ, (d, γ') ∈ U :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)

/-- Symmetry of the second mixed partial derivatives. -/
theorem partialSnd_partialFst_eq {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    partialSnd (partialFst Ψ) d γ = partialFst (partialSnd Ψ) d γ := by
  set Φ := uncurry Ψ with hΦ
  have hfd : ContDiffOn ℝ ∞ (fun q => fderiv ℝ Φ q) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hΨ).2
  have hdfd : DifferentiableAt ℝ (fun q => fderiv ℝ Φ q) (d, γ) :=
    differentiableAt_of_contDiffOn hU hfd hp
  have happ (v : ℝ × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ Φ q v) (d, γ) :=
    hdfd.clm_apply (differentiableAt_const v)
  have hfapp (v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ Φ q v) (d, γ) =
      (fderiv ℝ (fun q => fderiv ℝ Φ q) (d, γ)).flip v := by
    rw [fderiv_clm_apply hdfd (differentiableAt_const v)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ Φ (d, γ) :=
    (hΨ.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  -- left side
  have hL : partialSnd (partialFst Ψ) d γ = fderiv ℝ (fderiv ℝ Φ) (d, γ) (0, 1) (1, 0) := by
    have heq : (fun γ' => partialFst Ψ d γ') =ᶠ[𝓝 γ] fun γ' => fderiv ℝ Φ (d, γ') (1, 0) := by
      filter_upwards [eventually_snd_mem hU hp] with γ' hγ'
      exact partialFst_eq_fderiv hU hΨ hγ'
    unfold partialSnd
    rw [heq.deriv_eq, (hasDerivAt_snd_of_differentiableAt (E := ℝ) (happ (1, 0))).deriv,
      hfapp]
    rfl
  have hR : partialFst (partialSnd Ψ) d γ = fderiv ℝ (fderiv ℝ Φ) (d, γ) (1, 0) (0, 1) := by
    have heq : (fun d' => partialSnd Ψ d' γ) =ᶠ[𝓝 d] fun d' => fderiv ℝ Φ (d', γ) (0, 1) := by
      filter_upwards [eventually_fst_mem hU hp] with d' hd'
      exact partialSnd_eq_fderiv hU hΨ hd'
    unfold partialFst
    rw [heq.deriv_eq, (hasDerivAt_fst_of_differentiableAt (happ (0, 1))).deriv, hfapp]
    rfl
  rw [hL, hR, hsymm]

/-- `∂_γ^c ∂_d Ψ = ∂_d ∂_γ^c Ψ`. -/
theorem iteratedDeriv_partialFst (c : ℕ) :
    ∀ {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)}, IsOpen U → ContDiffOn ℝ ∞ (uncurry Ψ) U →
      ∀ {d γ : ℝ}, (d, γ) ∈ U →
        iteratedDeriv c (fun γ' => partialFst Ψ d γ') γ =
          partialFst (fun d' γ' => iteratedDeriv c (fun γ'' => Ψ d' γ'') γ') d γ := by
  induction c with
  | zero =>
    intro Ψ U _ _ d γ _
    simp [partialFst]
  | succ c ih =>
    intro Ψ U hU hΨ d γ hp
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun γ' => partialFst Ψ d γ') =ᶠ[𝓝 γ] fun γ' => partialFst (partialSnd Ψ) d
        γ' := by
      filter_upwards [eventually_snd_mem hU hp] with γ' hγ'
      exact partialSnd_partialFst_eq hU hΨ hγ'
    rw [h1.iteratedDeriv_eq, ih hU (contDiffOn_partialSnd hU hΨ) hp]
    congr 1
    funext d' γ'
    rw [iteratedDeriv_succ']
    rfl

theorem mixed_partialFst (a c : ℕ) {Ψ : ℝ → ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ (uncurry Ψ) U) {d γ : ℝ} (hp : (d, γ) ∈ U) :
    mixed a c (partialFst Ψ) d γ = mixed (a + 1) c Ψ d γ := by
  unfold mixed
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [eventually_fst_mem hU hp] with d' hd'
  rw [iteratedDeriv_partialFst c hU hΨ hd']
  rfl

theorem mixed_partialSnd (a c : ℕ) (Ψ : ℝ → ℝ → F) (d γ : ℝ) :
    mixed a c (partialSnd Ψ) d γ = mixed a (c + 1) Ψ d γ := by
  unfold mixed
  simp only [iteratedDeriv_succ']
  rfl

/-- First-order chain rule along a curve `y ↦ (u y, w y)`. -/
theorem hasDerivAt_comp {Ψ : ℝ → ℝ → F} {u w : ℝ → ℝ} {y : ℝ}
    (hΨ : DifferentiableAt ℝ (uncurry Ψ) (u y, w y)) (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) :
    HasDerivAt (fun y => Ψ (u y) (w y))
      (deriv u y • partialFst Ψ (u y) (w y) + deriv w y • partialSnd Ψ (u y) (w y)) y := by
  have h1 : HasDerivAt (fun y => (u y, w y)) (deriv u y, deriv w y) y :=
    hu.hasDerivAt.prodMk hw.hasDerivAt
  have h2 := hΨ.hasFDerivAt.comp_hasDerivAt y h1
  have hp1 : partialFst Ψ (u y) (w y) = fderiv ℝ (uncurry Ψ) (u y, w y) (1, 0) :=
    (hasDerivAt_fst_of_differentiableAt hΨ).deriv
  have hp2 : partialSnd Ψ (u y) (w y) = fderiv ℝ (uncurry Ψ) (u y, w y) (0, 1) :=
    (hasDerivAt_snd_of_differentiableAt (E := ℝ) hΨ).deriv
  have hv : ((deriv u y, deriv w y) : ℝ × ℝ) =
      deriv u y • ((1 : ℝ), (0 : ℝ)) + deriv w y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hp1, hp2, ← map_smul, ← map_smul, ← map_add, ← hv]
  exact h2

/-- Leibniz bound for iterated derivatives of a product on an open set. -/
lemma norm_iteratedDeriv_smul_le {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ} {g : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) {y : ℝ} (hy : y ∈ I) (n : ℕ) :
    ‖iteratedDeriv n (fun y => f y • g y) y‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedDeriv i f y‖ * ‖iteratedDeriv (n - i) g y‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hf hg hI.uniqueDiffOn hy (natCast_le_infty n)
  rw [iteratedFDerivWithin_of_isOpen n hI hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen i hI hy, iteratedFDerivWithin_of_isOpen (n - i) hI hy,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- **Chain rule bound.** If the derivatives of orders `1, …, m` of `u, w` at `y` are bounded by
`M` and all mixed partials `∂_d^a ∂_γ^c Ψ` with `a + c ≤ m` at `(u y, w y)` are bounded by `S`,
then `‖∂_y^m Ψ(u y, w y)‖ ≤ B · S`, with `B` depending only on `m` and `M`. -/
theorem norm_iteratedDeriv_comp_le (m : ℕ) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ψ : ℝ → ℝ → F) (U : Set (ℝ × ℝ)) (I : Set ℝ) (u w : ℝ → ℝ) (y S : ℝ),
      IsOpen U → IsOpen I → ContDiffOn ℝ ∞ (uncurry Ψ) U → ContDiffOn ℝ ∞ u I →
      ContDiffOn ℝ ∞ w I → MapsTo (fun y => (u y, w y)) I U → y ∈ I →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedDeriv i u y‖ ≤ M ∧ ‖iteratedDeriv i w y‖ ≤ M) →
      (∀ a c, a + c ≤ m → ‖mixed a c Ψ (u y) (w y)‖ ≤ S) →
      ‖iteratedDeriv m (fun y => Ψ (u y) (w y)) y‖ ≤ B * S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro Ψ U I u w y S _ _ _ _ _ _ _ _ hS
    have h := hS 0 0 le_rfl
    simp only [mixed, iteratedDeriv_zero] at h
    simpa using h
  | succ m =>
    have ih' : ∀ k, k < m + 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ψ : ℝ → ℝ → F) (U : Set (ℝ × ℝ))
        (I : Set ℝ) (u w : ℝ → ℝ) (y S : ℝ),
        IsOpen U → IsOpen I → ContDiffOn ℝ ∞ (uncurry Ψ) U → ContDiffOn ℝ ∞ u I →
        ContDiffOn ℝ ∞ w I → MapsTo (fun y => (u y, w y)) I U → y ∈ I →
        (∀ i, 1 ≤ i → i ≤ k → ‖iteratedDeriv i u y‖ ≤ M ∧ ‖iteratedDeriv i w y‖ ≤ M) →
        (∀ a c, a + c ≤ k → ‖mixed a c Ψ (u y) (w y)‖ ≤ S) →
        ‖iteratedDeriv k (fun y => Ψ (u y) (w y)) y‖ ≤ B * S := fun k hk => ih k hk
    choose! Bk hBk0 hBk using ih'
    refine ⟨2 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |M| * Bk (m - i), ?_, ?_⟩
    · apply mul_nonneg zero_le_two
      apply Finset.sum_nonneg
      intro i _
      have := hBk0 (m - i) (by omega)
      positivity
    intro Ψ U I u w y S hU hI hΨ hu hw hmap hy hM hS
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 (by omega))
    -- smoothness of the pieces
    have hcomp : ∀ {Ψ' : ℝ → ℝ → F}, ContDiffOn ℝ ∞ (uncurry Ψ') U →
        ContDiffOn ℝ ∞ (fun y => Ψ' (u y) (w y)) I := by
      intro Ψ' hΨ'
      exact hΨ'.comp (hu.prodMk hw) hmap
    have hdu : ContDiffOn ℝ ∞ (deriv u) I := ((contDiffOn_infty_iff_deriv_of_isOpen hI).mp hu).2
    have hdw : ContDiffOn ℝ ∞ (deriv w) I := ((contDiffOn_infty_iff_deriv_of_isOpen hI).mp hw).2
    have hG1 := hcomp (contDiffOn_partialFst hU hΨ)
    have hG2 := hcomp (contDiffOn_partialSnd hU hΨ)
    -- the first derivative on `I`
    have hderiv : deriv (fun y => Ψ (u y) (w y)) =ᶠ[𝓝 y]
        fun y => deriv u y • partialFst Ψ (u y) (w y) + deriv w y • partialSnd Ψ (u y) (w y) := by
      filter_upwards [hI.mem_nhds hy] with y' hy'
      exact (hasDerivAt_comp (differentiableAt_of_contDiffOn hU hΨ (hmap hy'))
        (differentiableAt_of_contDiffOn hI hu hy')
        (differentiableAt_of_contDiffOn hI hw hy')).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
    have hA : ContDiffAt ℝ m (fun y => deriv u y • partialFst Ψ (u y) (w y)) y :=
      ((hdu.smul hG1).contDiffAt (hI.mem_nhds hy)).of_le (natCast_le_infty m)
    have hB : ContDiffAt ℝ m (fun y => deriv w y • partialSnd Ψ (u y) (w y)) y :=
      ((hdw.smul hG2).contDiffAt (hI.mem_nhds hy)).of_le (natCast_le_infty m)
    have hadd := iteratedDeriv_add (n := m) hA hB
    rw [show
        (fun y => deriv u y • partialFst Ψ (u y) (w y) + deriv w y • partialSnd Ψ (u y) (w y)) =
      (fun y => deriv u y • partialFst Ψ (u y) (w y)) + fun y => deriv w y • partialSnd Ψ (u y)
          (w y)
      from rfl, hadd]
    -- bound each Leibniz term
    have hterm : ∀ (v : ℝ → ℝ) (Ψ' : ℝ → ℝ → F), ContDiffOn ℝ ∞ v I →
        ContDiffOn ℝ ∞ (uncurry Ψ') U →
        (∀ i, 1 ≤ i → i ≤ m + 1 → ‖iteratedDeriv i v y‖ ≤ M) →
        (∀ a c, a + c ≤ m → ‖mixed a c Ψ' (u y) (w y)‖ ≤ S) →
        ‖iteratedDeriv m (fun y => deriv v y • Ψ' (u y) (w y)) y‖ ≤
          (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |M| * Bk (m - i)) * S := by
      intro v Ψ' hv hΨ' hvM hΨ'S
      have hdv : ContDiffOn ℝ ∞ (deriv v) I :=
        ((contDiffOn_infty_iff_deriv_of_isOpen hI).mp hv).2
      refine (norm_iteratedDeriv_smul_le hI hdv (hcomp hΨ') hy m).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      have h1 : ‖iteratedDeriv i (deriv v) y‖ ≤ |M| := by
        rw [← iteratedDeriv_succ']
        exact (hvM (i + 1) (by omega) (by omega)).trans (le_abs_self M)
      have h2 : ‖iteratedDeriv (m - i) (fun y => Ψ' (u y) (w y)) y‖ ≤ Bk (m - i) * S := by
        apply hBk (m - i) (by omega) Ψ' U I u w y S hU hI hΨ' hu hw hmap hy
        · intro i' h1' h2'
          exact hM i' h1' (by omega)
        · intro a c hac
          exact hΨ'S a c (by omega)
      have hB0 := hBk0 (m - i) (by omega)
      calc (m.choose i : ℝ) * ‖iteratedDeriv i (deriv v) y‖ *
            ‖iteratedDeriv (m - i) (fun y => Ψ' (u y) (w y)) y‖
          ≤ (m.choose i : ℝ) * |M| * (Bk (m - i) * S) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (norm_nonneg _) (by positivity)
        _ = (m.choose i : ℝ) * |M| * Bk (m - i) * S := by ring
    have e1 :=
        hterm u (partialFst Ψ) hu (contDiffOn_partialFst hU hΨ) (fun i h1 h2 => (hM i h1 h2).1)
      (fun a c hac => by rw [mixed_partialFst a c hU hΨ (hmap hy)]; exact hS (a + 1) c (by omega))
    have e2 :=
        hterm w (partialSnd Ψ) hw (contDiffOn_partialSnd hU hΨ) (fun i h1 h2 => (hM i h1 h2).2)
      (fun a c hac => by rw [mixed_partialSnd]; exact hS a (c + 1) (by omega))
    calc ‖iteratedDeriv m (fun y => deriv u y • partialFst Ψ (u y) (w y)) y +
          iteratedDeriv m (fun y => deriv w y • partialSnd Ψ (u y) (w y)) y‖
        ≤ ‖iteratedDeriv m (fun y => deriv u y • partialFst Ψ (u y) (w y)) y‖ +
          ‖iteratedDeriv m (fun y => deriv w y • partialSnd Ψ (u y) (w y)) y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add e1 e2
      _ = _ := by ring


end AnalyticRankExpDecay.MixedPartials

end
