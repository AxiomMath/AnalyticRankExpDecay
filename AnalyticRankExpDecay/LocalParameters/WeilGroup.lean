module

public import AnalyticRankExpDecay.LocalParameters.GeometricFrobenius

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The Weil group of `ℚ_p`: Frobenius degree and a ramified quadratic character

Two facts about `W_{ℚ_p}` used by the explicit parameter system (`Explicit.lean`):

* the Frobenius degree `n` of `w ∈ W_{ℚ_p}` is unique, because the residue ring of the integers
  `𝒪` of `ℚ̄_p` is not finite (it contains a root of `X^n - X^m - 1` for every `m < n`); so it
  defines a homomorphism `frobDegreeHom : W_{ℚ_p} →* ℤ`;
* the quadratic character `sqrtSign : σ ↦ σ(√p)/√p` of `Gal(ℚ̄_p/ℚ_p)` is ramified: some inertia
  element moves `√p` (`exists_inertia_neg_sqrtPL`). The key step is that an element with
  `σ₀(√p) = -√p` acts trivially modulo `𝔪` on the integers fixed by the stabilizer of `√p`
  (`smul_sub_mem_of_fixed`).

The facts on `𝒪` used here (Galois action, invariants, the prime `padicMaximalIdeal p`,
continuity) are those of `GeometricFrobenius.lean`.

## Main results

* `frobeniusRelation_unique`: the Frobenius degree is unique.
* `frobDegree`, `frobDegreeHom`: the Frobenius degree, as a homomorphism `W_{ℚ_p} →* ℤ`.
* `frobDegree_of_isPadicInertia`: inertia elements have degree `0`.
* `exists_inertia_neg_sqrtPL`: some inertia element of `Gal(ℚ̄_p/ℚ_p)` moves `√p`.
* `sqrtSign`, `sqrtStabilizer`: the ramified quadratic character and its kernel.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

open Polynomial AnalyticRankExpDecay

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

lemma p_inv_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-! ### The Frobenius degree -/

lemma algebraMap_injective : Function.Injective (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p])) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (AlgebraicClosure ℚ_[p])]
  exact (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp
    (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])

lemma one_notMem_padicMaximalIdeal : (1 : PadicIntegers p) ∉ padicMaximalIdeal p := fun h =>
  (padicMaximalIdeal_isPrime (p := p)).ne_top ((Ideal.eq_top_iff_one _).mpr h)

/-- For `m < n`, the integers `𝒪` contain a root of `X^n - X^m - 1`. -/
lemma exists_root_pow_sub_pow_sub_one {m n : ℕ} (hmn : m < n) :
    ∃ x : PadicIntegers p, x ^ n - x ^ m - 1 = 0 := by
  set f : ℤ_[p][X] := X ^ n - (X ^ m + 1) with hf
  have hdeg : (X ^ m + 1 : ℤ_[p][X]).degree < n := by
    calc (X ^ m + 1 : ℤ_[p][X]).degree ≤ m := by
          refine (degree_add_le _ _).trans (max_le ?_ ?_)
          · exact degree_X_pow_le m
          · rw [degree_one]; exact_mod_cast Nat.zero_le m
      _ < n := by exact_mod_cast hmn
  have hmon : f.Monic := monic_X_pow_sub hdeg
  have hfdeg : f.degree ≠ 0 := by
    rw [hf, degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow])]
    rw [degree_X_pow]; exact_mod_cast (Nat.zero_le m).trans_lt hmn |>.ne'
  have hinj : Function.Injective (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p])) :=
    algebraMap_injective
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p])))
    (by rwa [degree_map_eq_of_injective hinj])
  · have hint : IsIntegral ℤ_[p] x := ⟨f, hmon, by rwa [IsRoot, eval_map] at hx⟩
    refine ⟨⟨x, hint⟩, Subtype.ext ?_⟩
    rw [IsRoot, eval_map, ← aeval_def] at hx
    simp only [hf, map_sub, map_add, map_pow, aeval_X, map_one] at hx
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, OneMemClass.coe_one,
      ZeroMemClass.coe_zero]
    rw [← hx]; ring

/-- The Frobenius degree is unique. -/
lemma frobeniusRelation_unique {σ : PadicGalois p} {a b a' b' : ℕ}
    (h : FrobeniusRelation σ a b) (h' : FrobeniusRelation σ a' b') :
    (b : ℤ) - a = (b' : ℤ) - a' := by
  set mk := Ideal.Quotient.mk (padicMaximalIdeal p)
  have key : ∀ x : PadicIntegers p, mk x ^ (p ^ (b + a')) = mk x ^ (p ^ (a + b')) := by
    intro x
    calc mk x ^ (p ^ (b + a')) = (mk x ^ (p ^ b)) ^ (p ^ a') := by rw [pow_add, pow_mul]
      _ = (mk (galoisOnIntegers σ x) ^ (p ^ a)) ^ (p ^ a') := by rw [h x]
      _ = (mk (galoisOnIntegers σ x) ^ (p ^ a')) ^ (p ^ a) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (mk x ^ (p ^ b')) ^ (p ^ a) := by rw [h' x]
      _ = mk x ^ (p ^ (a + b')) := by rw [← pow_mul, ← pow_add, add_comm]
  have hp1 : 1 < p := hp.out.one_lt
  suffices hM : b + a' = a + b' by omega
  by_contra hne
  have hlt := lt_or_gt_of_ne hne
  have aux : ∀ M M' : ℕ, M < M' → (∀ x : PadicIntegers p, mk x ^ (p ^ M) = mk x ^ (p ^ M')) →
      False := by
    intro M M' hMM hx
    obtain ⟨x, hx0⟩ := exists_root_pow_sub_pow_sub_one (p := p)
      (Nat.pow_lt_pow_right hp1 hMM)
    have : mk (x ^ p ^ M' - x ^ p ^ M - 1) = 0 := by rw [hx0, map_zero]
    rw [mk.map_sub, mk.map_sub, mk.map_pow, mk.map_pow, ← hx x, sub_self, zero_sub,
      neg_eq_zero, mk.map_one] at this
    exact one_notMem_padicMaximalIdeal (Ideal.Quotient.eq_zero_iff_mem.mp this)
  rcases hlt with hlt | hlt
  · exact aux _ _ hlt key
  · exact aux _ _ hlt fun x => (key x).symm

/-- The Frobenius degree of an element of the Weil group. -/
noncomputable def frobDegree (w : weilGroup p) : ℤ :=
  ((w.2 : ∃ a b : ℕ, FrobeniusRelation (w : PadicGalois p) a b).choose_spec.choose : ℤ) -
    (w.2 : ∃ a b : ℕ, FrobeniusRelation (w : PadicGalois p) a b).choose

lemma hasFrobeniusDegree_iff (w : weilGroup p) (n : ℤ) :
    HasFrobeniusDegree (w : PadicGalois p) n ↔ frobDegree w = n := by
  have hw : ∃ a b : ℕ, FrobeniusRelation (w : PadicGalois p) a b := w.2
  constructor
  · rintro ⟨a, b, rfl, hab⟩
    exact frobeniusRelation_unique hw.choose_spec.choose_spec hab
  · rintro rfl
    exact ⟨_, _, rfl, hw.choose_spec.choose_spec⟩

lemma hasFrobeniusDegree_frobDegree (w : weilGroup p) :
    HasFrobeniusDegree (w : PadicGalois p) (frobDegree w) :=
  (hasFrobeniusDegree_iff w _).mpr rfl

lemma frobeniusRelation_mul {σ τ : PadicGalois p} {a b c d : ℕ} (h : FrobeniusRelation σ a b)
    (h' : FrobeniusRelation τ c d) : FrobeniusRelation (σ * τ) (a + c) (d + b) := fun x => by
  have e : galoisOnIntegers (σ * τ) x = galoisOnIntegers σ (galoisOnIntegers τ x) := rfl
  set m := Ideal.Quotient.mk (padicMaximalIdeal p)
  calc m (galoisOnIntegers (σ * τ) x) ^ (p ^ (a + c))
      = (m (galoisOnIntegers σ (galoisOnIntegers τ x)) ^ (p ^ a)) ^ (p ^ c) := by
        rw [e, pow_add, pow_mul]
    _ = (m (galoisOnIntegers τ x) ^ (p ^ c)) ^ (p ^ b) := by
        rw [h, ← pow_mul, ← pow_mul, mul_comm]
    _ = m x ^ (p ^ (d + b)) := by
        rw [h', ← pow_mul, pow_add]

lemma frobDegree_mul (v w : weilGroup p) : frobDegree (v * w) = frobDegree v + frobDegree w := by
  obtain ⟨a, b, hab, h⟩ := hasFrobeniusDegree_frobDegree v
  obtain ⟨c, d, hcd, h'⟩ := hasFrobeniusDegree_frobDegree w
  rw [← hasFrobeniusDegree_iff]
  exact ⟨a + c, d + b, by push_cast; omega, frobeniusRelation_mul h h'⟩

lemma isPadicInertia_iff_frobeniusRelation (σ : PadicGalois p) :
    IsPadicInertia σ ↔ FrobeniusRelation σ 0 0 := by
  simp [IsPadicInertia, FrobeniusRelation]

lemma frobDegree_of_isPadicInertia {w : weilGroup p} (hw : IsPadicInertia (w : PadicGalois p)) :
    frobDegree w = 0 := by
  rw [← hasFrobeniusDegree_iff]
  exact ⟨0, 0, rfl, (isPadicInertia_iff_frobeniusRelation _).mp hw⟩

lemma isPadicInertia_one : IsPadicInertia (1 : PadicGalois p) := fun _ => rfl

/-- The Frobenius degree as a homomorphism `W_{ℚ_p} →* ℤ`. -/
noncomputable def frobDegreeHom : weilGroup p →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (frobDegree w)
  map_one' := by
    rw [frobDegree_of_isPadicInertia (w := 1) isPadicInertia_one]; rfl
  map_mul' v w := by rw [frobDegree_mul]; rfl

@[simp] lemma frobDegreeHom_apply (w : weilGroup p) :
    frobDegreeHom w = Multiplicative.ofAdd (frobDegree w) := rfl

/-! ### A square root of `p` -/

lemma exists_sqrtPL : ∃ x : AlgebraicClosure ℚ_[p], x ^ 2 = (p : AlgebraicClosure ℚ_[p]) :=
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- A chosen square root of `p` in `ℚ̄_p`. -/
noncomputable def sqrtPL : AlgebraicClosure ℚ_[p] := (exists_sqrtPL (p := p)).choose

lemma sqrtPL_sq : sqrtPL (p := p) ^ 2 = (p : AlgebraicClosure ℚ_[p]) :=
  (exists_sqrtPL (p := p)).choose_spec

lemma isIntegral_sqrtPL : IsIntegral ℤ_[p] (sqrtPL (p := p)) :=
  ⟨X ^ 2 - C (p : ℤ_[p]), monic_X_pow_sub_C _ (by norm_num), by
    rw [← aeval_def]; simp [sqrtPL_sq]⟩

/-- `√p` as an integer of `ℚ̄_p`. -/
noncomputable def sqrtP : PadicIntegers p := ⟨sqrtPL, isIntegral_sqrtPL⟩

@[simp] lemma sqrtP_val : ((sqrtP (p := p) : PadicIntegers p) : AlgebraicClosure ℚ_[p]) =
    sqrtPL := rfl

lemma sqrtP_sq : sqrtP (p := p) ^ 2 = (p : PadicIntegers p) :=
  Subtype.ext (by simp [sqrtPL_sq])

lemma sqrtPL_ne_zero : sqrtPL (p := p) ≠ 0 := by
  intro h
  have h2 := sqrtPL_sq (p := p)
  rw [h, zero_pow two_ne_zero] at h2
  exact hp.out.ne_zero (by exact_mod_cast h2.symm)

lemma sqrtPL_ne_neg : sqrtPL (p := p) ≠ -sqrtPL := by
  intro h
  have : (2 : AlgebraicClosure ℚ_[p]) * sqrtPL = 0 := by
    rw [two_mul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  rcases mul_eq_zero.mp this with h2 | h2
  · exact two_ne_zero h2
  · exact sqrtPL_ne_zero h2

lemma galois_sqrtPL (σ : PadicGalois p) : σ sqrtPL = sqrtPL ∨ σ sqrtPL = -sqrtPL := by
  have : (σ sqrtPL) ^ 2 = sqrtPL (p := p) ^ 2 := by
    rw [← map_pow, sqrtPL_sq, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp this

lemma galois_smul_sqrtP (σ : PadicGalois p) :
    σ • sqrtP (p := p) = sqrtP ∨ σ • sqrtP (p := p) = -sqrtP := by
  rcases galois_sqrtPL σ with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma algebraMap_integers_injective :
    Function.Injective (algebraMap ℤ_[p] (PadicIntegers p)) := fun _a _b h =>
  algebraMap_injective (p := p) (congrArg Subtype.val h)

lemma exists_galois_neg_sqrtPL : ∃ σ : PadicGalois p, σ sqrtPL = -sqrtPL := by
  by_contra h
  push Not at h
  have hfix : ∀ σ : PadicGalois p, σ • sqrtP (p := p) = sqrtP := fun σ =>
    (galois_smul_sqrtP σ).resolve_right fun h1 => h σ (congrArg Subtype.val h1)
  obtain ⟨c, hc⟩ := Algebra.IsInvariant.isInvariant (A := ℤ_[p]) (G := PadicGalois p) _ hfix
  have hc2 : c ^ 2 = p := by
    apply algebraMap_integers_injective (p := p)
    rw [map_pow, hc, sqrtP_sq, map_natCast]
  have hmax : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    have h2 : c ^ 2 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [hc2, PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime.mem_of_pow_mem 2 h2
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hmax
  obtain ⟨t, rfl⟩ := hmax
  have h3 : (p : ℤ_[p]) * (p * t ^ 2) = p * 1 := by rw [mul_one]; nth_rewrite 3 [← hc2]; ring
  have h4 := mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h3
  exact PadicInt.p_nonunit ⟨Units.mkOfMulEqOne _ _ h4, rfl⟩

lemma smul_mem_padicMaximalIdeal (σ : PadicGalois p) {x : PadicIntegers p}
    (hx : x ∈ padicMaximalIdeal p) : σ • x ∈ padicMaximalIdeal p := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn
  refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨σ • y, ?_⟩⟩
  rw [← smul_pow', ← hy, smul_mul']
  congr 1
  exact (map_natCast (MulSemiringAction.toRingHom (PadicGalois p) (PadicIntegers p) σ) p).symm

/-- The key step: if `σ₀(√p) = -√p`, then `σ₀` acts trivially modulo `𝔪` on the integers fixed by
the stabilizer of `√p`. -/
lemma smul_sub_mem_of_fixed {σ₀ : PadicGalois p} (hσ₀ : σ₀ sqrtPL = -sqrtPL)
    (a : PadicIntegers p) (ha : ∀ h : PadicGalois p, h • sqrtP (p := p) = sqrtP → h • a = a) :
    σ₀ • a - a ∈ padicMaximalIdeal p := by
  set s := sqrtP (p := p)
  have hs : σ₀ • s = -s := Subtype.ext hσ₀
  have hsinv : σ₀⁻¹ • s = -s := by
    have : σ₀⁻¹ • (σ₀ • s) = s := inv_smul_smul σ₀ s
    rw [hs, smul_neg] at this
    exact neg_eq_iff_eq_neg.mp this
  set b := σ₀ • a - a with hb
  have key : ∀ g : PadicGalois p, g • b = b ∧ g • s = s ∨ g • b = -b ∧ g • s = -s := by
    intro g
    rcases galois_smul_sqrtP g with hg | hg
    · left
      refine ⟨?_, hg⟩
      have h1 : g • a = a := ha g hg
      have h2 : (σ₀⁻¹ * g * σ₀) • a = a := ha _ (by
        rw [mul_smul, mul_smul, hs, smul_neg, hg, smul_neg, hsinv, neg_neg])
      have h3 : g • (σ₀ • a) = σ₀ • a := by
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2; exact h2
      rw [hb, smul_sub, h1, h3]
    · right
      refine ⟨?_, hg⟩
      have h1 : g • a = σ₀ • a := by
        have := ha (σ₀⁻¹ * g) (by rw [mul_smul, hg, smul_neg, hsinv, neg_neg])
        rw [mul_smul, inv_smul_eq_iff] at this; exact this
      have h3 : g • (σ₀ • a) = a := by
        have := ha (g * σ₀) (by rw [mul_smul, hs, smul_neg, hg, neg_neg])
        rw [mul_smul] at this; exact this
      rw [hb, smul_sub, h1, h3, neg_sub]
  have hbs : ∀ g : PadicGalois p, g • (b * s) = b * s := fun g => by
    rcases key g with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [smul_mul', h1, h2]
    · rw [smul_mul', h1, h2, neg_mul_neg]
  have hb2 : ∀ g : PadicGalois p, g • (b ^ 2) = b ^ 2 := fun g => by
    rcases key g with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [smul_pow', h1]
    · rw [smul_pow', h1, neg_sq]
  obtain ⟨c, hc⟩ := Algebra.IsInvariant.isInvariant (A := ℤ_[p]) (G := PadicGalois p) _ hbs
  obtain ⟨d, hd⟩ := Algebra.IsInvariant.isInvariant (A := ℤ_[p]) (G := PadicGalois p) _ hb2
  have hcd : c ^ 2 = d * p := by
    apply algebraMap_integers_injective (p := p)
    rw [map_pow, hc, map_mul, hd, map_natCast, ← sqrtP_sq]
    ring
  have hmax : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    have h2 : c ^ 2 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [hcd, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime.mem_of_pow_mem 2 h2
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hmax
  obtain ⟨t, rfl⟩ := hmax
  have hbt : b = algebraMap ℤ_[p] (PadicIntegers p) t * s := by
    have hs0 : s ≠ 0 := fun h => sqrtPL_ne_zero (congrArg Subtype.val h)
    have : (b - algebraMap ℤ_[p] (PadicIntegers p) t * s) * s = 0 := by
      rw [sub_mul, ← hc, map_mul, map_natCast, ← sqrtP_sq]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs0)
  refine ⟨2, Ideal.mem_span_singleton'.mpr ⟨algebraMap ℤ_[p] (PadicIntegers p) t ^ 2, ?_⟩⟩
  rw [hbt, mul_pow, sqrtP_sq]

/-- **A ramified element**: some inertia element of `Gal(ℚ̄_p/ℚ_p)` moves `√p`. -/
lemma exists_inertia_neg_sqrtPL :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ sqrtPL = -sqrtPL := by
  obtain ⟨σ₀, hσ₀⟩ := exists_galois_neg_sqrtPL (p := p)
  let H : Subgroup (PadicGalois p) := MulAction.stabilizer (PadicGalois p) (sqrtP (p := p))
  have hHopen : IsOpen (H : Set (PadicGalois p)) := by
    have := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (sqrtPL (p := p))
    convert this using 1
    ext g
    simp only [H, SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, smul_val,
      sqrtP_val]
    rfl
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hHopen).isCompact
  let : TopologicalSpace (PadicIntegers p) := ⊥
  have : DiscreteTopology (PadicIntegers p) := ⟨rfl⟩
  have : ContinuousSMul (PadicGalois p) (PadicIntegers p) := continuousSMul_integers
  let A := FixedPoints.subalgebra ℤ_[p] (PadicIntegers p) H
  have : Algebra.IsInvariant A (PadicIntegers p) H := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have := padicMaximalIdeal_isPrime (p := p)
  set Q := padicMaximalIdeal p
  have hQ : Q = Q.map (MulSemiringAction.toRingEquiv (PadicGalois p) (PadicIntegers p) σ₀) := by
    apply le_antisymm
    · intro x hx
      rw [← smul_inv_smul σ₀ x]
      exact Ideal.mem_map_of_mem _ (smul_mem_padicMaximalIdeal σ₀⁻¹ hx)
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact smul_mem_padicMaximalIdeal σ₀ hx
  let r0 := Ideal.quotientEquiv Q Q
    (MulSemiringAction.toRingEquiv (PadicGalois p) (PadicIntegers p) σ₀) hQ
  have hr0 : ∀ x, r0 (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk Q (σ₀ • x) := fun x => rfl
  let r : (PadicIntegers p ⧸ Q) ≃ₐ[A ⧸ Q.under A] (PadicIntegers p ⧸ Q) :=
    { r0 with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change r0 (Ideal.Quotient.mk Q (a : PadicIntegers p)) = Ideal.Quotient.mk Q a
        rw [hr0, Ideal.Quotient.eq]
        exact smul_sub_mem_of_fixed hσ₀ a fun h hh => a.2 ⟨h, hh⟩ }
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H)
    (Q.under A) Q r
  have hτs : ((τ : H) : PadicGalois p)⁻¹ • sqrtP (p := p) = sqrtP := by
    rw [inv_smul_eq_iff]; exact ((τ : H).2 : _).symm
  refine ⟨σ₀ * ((τ : H) : PadicGalois p)⁻¹, fun x => ?_, ?_⟩
  · change Ideal.Quotient.mk Q ((σ₀ * ((τ : H) : PadicGalois p)⁻¹) • x) = Ideal.Quotient.mk Q x
    rw [mul_smul, ← hr0]
    change r (Ideal.Quotient.mk Q _) = _
    rw [← hτ, Ideal.Quotient.stabilizerHom_apply]
    congr 1
    exact smul_inv_smul ((τ : H) : PadicGalois p) x
  · have := congrArg Subtype.val (show (σ₀ * ((τ : H) : PadicGalois p)⁻¹) • sqrtP (p := p) =
        -sqrtP from by rw [mul_smul, hτs]; exact Subtype.ext hσ₀)
    exact this

/-! ### The ramified quadratic character -/

open Classical in
/-- The quadratic character `σ ↦ σ(√p)/√p ∈ {±1}` of `Gal(ℚ̄_p/ℚ_p)`. -/
noncomputable def sqrtSign : PadicGalois p →* ℤˣ where
  toFun σ := if σ sqrtPL = sqrtPL then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne := sqrtPL_ne_neg (p := p)
    rcases galois_sqrtPL σ with h1 | h1 <;> rcases galois_sqrtPL τ with h2 | h2 <;>
      simp [AlgEquiv.mul_apply, h1, h2, map_neg, hne.symm]

lemma sqrtSign_eq_one_iff (σ : PadicGalois p) : sqrtSign σ = 1 ↔ σ sqrtPL = sqrtPL := by
  simp only [sqrtSign, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; decide

lemma sqrtSign_eq_neg_one_of (σ : PadicGalois p) (h : σ sqrtPL = -sqrtPL) : sqrtSign σ = -1 := by
  have hne : σ sqrtPL ≠ sqrtPL := fun h' => sqrtPL_ne_neg (p := p) (h'.symm.trans h)
  simp [sqrtSign, hne]

/-- The open subgroup of `Gal(ℚ̄_p/ℚ_p)` fixing `√p`. -/
noncomputable def sqrtStabilizer : OpenSubgroup (PadicGalois p) :=
  ⟨MulAction.stabilizer (PadicGalois p) (sqrtPL (p := p)),
    stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) _⟩

lemma sqrtSign_of_mem_sqrtStabilizer {σ : PadicGalois p} (h : σ ∈ sqrtStabilizer (p := p)) :
    sqrtSign σ = 1 :=
  (sqrtSign_eq_one_iff σ).mpr h


end AnalyticRankExpDecay.LocalParameters

end
