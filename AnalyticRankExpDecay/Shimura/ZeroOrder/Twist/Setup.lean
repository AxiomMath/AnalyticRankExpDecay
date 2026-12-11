module

import Mathlib.Tactic.TypeStar
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Lift -- shake: keep
public import AnalyticRankExpDecay.Twists.AtkinLi.Core -- shake: keep

/-!
# Separation at a squareful prime: the setting `q = p^a M`

Let `g` be a newform of level `q` and `p` a prime with `p² ∣ q`. `Setup g` fixes the decomposition
`q = p^a M`, `a ≥ 2`, `p ∤ M`, and a working exponent `L = 6a`, large enough for every congruence
used in `Twist/*`. With it come integral representatives of the two coordinates of
`SL₂(ℤ/q) = SL₂(ℤ/p^a) × SL₂(ℤ/M)`, the Atkin–Lehner matrices at `p`, and the eigenvalue of `g`
under them.

## Main definitions

* `Setup g`: a prime `p` with `q = p^a M`, `a ≥ 2`, `p ∤ M`.
* `liftM S Y`, `liftP S x`: lifts to `SL₂(ℤ)` of `Y ∈ SL₂(ℤ/M)` (`≡ 1 mod p^L`) and of
  `x ∈ SL₂(ℤ/p^a)` (`≡ 1 mod M`).
* `sLift S`: a lift of `[[0, -1], [1, 0]]` modulo `p^L` that is `≡ 1 (mod M)`.
* `alGL S c = sLift S · diag(p^c, 1)`, an Atkin–Lehner matrix of level `p^c M` for `p^c` (`c ≤ L`).
* `alEig S`: the eigenvalue of `g` under `alGL S a`.
* `IsMLiftAt`, `IsMLift`: integral lifts of `Z ∈ SL₂(ℤ/M)` that are locally in `Γ₁(p^c)`, resp.
  `≡ 1 (mod p^L)`.
* `pCell S b`, `mCell S c'`: the elements of `SL₂(ℤ/p^a)`, `SL₂(ℤ/M)` with lower-left entry of
  `p`-adic denominator `p^b`, resp. with `gcd(Y₁₀, M) = c'`.

## Main results

* `isAtkinLehnerMatrix_alMat`: `alMat S c` is an Atkin–Lehner matrix for `c ≤ L`.
* `slash_alGL`: `g ∣ alGL S a = alEig S • g`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

/-- The decomposition `q = p^a M` at a squareful prime `p`. -/
structure Setup (g : HolomorphicNewform) where
  /-- the prime -/
  p : ℕ
  /-- its exponent in `q` -/
  a : ℕ
  /-- the prime-to-`p` part of `q` -/
  M : ℕ
  hp : p.Prime
  ha : 2 ≤ a
  hqM : g.q = p ^ a * M
  hpM : ¬ p ∣ M

variable {g : HolomorphicNewform} (S : Setup g)

instance Setup.neZero_p : NeZero S.p := ⟨S.hp.ne_zero⟩

instance Setup.neZero_M : NeZero S.M := ⟨by
  intro h; have := NeZero.ne g.q; rw [S.hqM, h, mul_zero] at this; exact this rfl⟩

/-- The working exponent `L = 6a`. -/
def Setup.L : ℕ := 6 * S.a

theorem Setup.coprime_pow_M (n : ℕ) : Nat.Coprime (S.p ^ n) S.M :=
  Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd S.hp).mpr S.hpM)

/-- `p` as a unit modulo `M`. -/
def primeUnit : (ZMod S.M)ˣ :=
  ZMod.unitOfCoprime S.p ((Nat.Prime.coprime_iff_not_dvd S.hp).mpr S.hpM)

theorem coe_primeUnit : ((primeUnit S : (ZMod S.M)ˣ) : ZMod S.M) = S.p := ZMod.coe_unitOfCoprime _ _

/-- Reduction `SL₂(ℤ) → SL₂(ℤ/N)`. -/
abbrev redZ (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- The `M`-part lift: `≡ Y (mod M)`, `≡ 1 (mod p^L)`. -/
def liftM (Y : SL(2, ZMod S.M)) : SL(2, ℤ) :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L).symm Y).choose

theorem redZ_liftM (Y : SL(2, ZMod S.M)) : redZ S.M (liftM S Y) = Y :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L).symm Y).choose_spec.1

theorem redZ_liftM_p (Y : SL(2, ZMod S.M)) : redZ (S.p ^ S.L) (liftM S Y) = 1 :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L).symm Y).choose_spec.2

/-- The `p`-part lift: `≡ x (mod p^a)`, `≡ 1 (mod M)`. -/
def liftP (x : SL(2, ZMod (S.p ^ S.a))) : SL(2, ℤ) :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.a) x).choose

theorem redZ_liftP (x : SL(2, ZMod (S.p ^ S.a))) : redZ (S.p ^ S.a) (liftP S x) = x :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.a) x).choose_spec.1

theorem redZ_liftP_M (x : SL(2, ZMod (S.p ^ S.a))) : redZ S.M (liftP S x) = 1 :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.a) x).choose_spec.2

/-- `[[0,-1],[1,0]]` over any commutative ring. -/
def sMat (R : Type*) [CommRing R] : SL(2, R) :=
  ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The upper unipotent `[[1,t],[0,1]]`. -/
def upperUnip {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The lower unipotent `[[1,0],[t,1]]`. -/
def lowerUnip {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨!![1, 0; t, 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- `sLift ≡ [[0,-1],[1,0]] (mod p^L)`, `sLift ≡ 1 (mod M)`. -/
def sLift : SL(2, ℤ) :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L) (sMat (ZMod (S.p ^ S.L)))).choose

theorem redZ_sLift : redZ (S.p ^ S.L) (sLift S) = sMat (ZMod (S.p ^ S.L)) :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L) _).choose_spec.1

theorem redZ_sLift_M : redZ S.M (sLift S) = 1 :=
  (Hecke.exists_lift_one_mod_coprime (S.coprime_pow_M S.L) _).choose_spec.2

/-- `diag(p^t, 1)` in `GL₂(ℝ)`. -/
def scaleP (t : ℕ) : GL (Fin 2) ℝ := scaleGL (S.p ^ t)

/-- `sLift · diag(p^c, 1)`, an Atkin–Lehner matrix of level `p^c M` for `p^c` (`c ≤ L`). -/
def alMat (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (sLift S : Matrix (Fin 2) (Fin 2) ℤ) * !![(S.p : ℤ) ^ c, 0; 0, 1]

/-- `sLift · diag(p^c, 1)` in `GL₂(ℝ)`. -/
def alGL (c : ℕ) : GL (Fin 2) ℝ := ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ) * scaleP S c

/-- Entries of a reduction. -/
theorem redZ_apply (N : ℕ) (A : SL(2, ℤ)) (i j : Fin 2) :
    (redZ N A) i j = ((A i j : ℤ) : ZMod N) := rfl

/-- `A ≡ B (mod N)` read off entrywise against an integer representative `b` of `B i j`. -/
theorem dvd_sub_of_redZ_eq {N : ℕ} {A : SL(2, ℤ)} {B : SL(2, ZMod N)} (h : redZ N A = B)
    (i j : Fin 2) {b : ℤ} (hb : ((b : ℤ) : ZMod N) = B i j) : (N : ℤ) ∣ A i j - b := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at *
  rw [← redZ_apply, h, hb]

/-- `σ ≡ 1 (mod N)` gives `N ∣ σ - 1` entrywise. -/
theorem dvd_sub_one_of_redZ {N : ℕ} {σ : SL(2, ℤ)} (h : redZ N σ = 1) (i j : Fin 2) :
    (N : ℤ) ∣ σ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congrArg (fun A : SL(2, ZMod N) => (A : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) h
  simp only [Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one, eq_intCast] at this
  push_cast
  rw [this]
  fin_cases i <;> fin_cases j <;> simp

/-- An entry of a reduction `redZ N σ = x`. -/
private theorem entry_of_redZ {N : ℕ} {σ : SL(2, ℤ)} {x : SL(2, ZMod N)} (h : redZ N σ = x)
    (i j : Fin 2) : ((σ i j : ℤ) : ZMod N) = x i j := by
  rw [← h]; simp

/-- `σ ≡ 1 (mod N)` gives `N ∣ σ₁₀`. -/
private theorem dvd_one_zero_of_redZ_eq_one {N : ℕ} [NeZero N] {σ : SL(2, ℤ)}
    (h : redZ N σ = 1) : (N : ℤ) ∣ σ 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [entry_of_redZ h]; simp)

/-- `σ ≡ 1 (mod N)` gives `N ∣ σ₁₁ - 1`. -/
private theorem dvd_one_one_sub_of_redZ_eq_one {N : ℕ} [NeZero N] {σ : SL(2, ℤ)}
    (h : redZ N σ = 1) : (N : ℤ) ∣ σ 1 1 - 1 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [entry_of_redZ h]; simp)

/-- `alMat S c` is an Atkin–Lehner matrix of level `p^c M` for `p^c`, for `c ≤ L`. -/
theorem isAtkinLehnerMatrix_alMat {c : ℕ} (hc : c ≤ S.L) :
    IsAtkinLehnerMatrix (S.p ^ c * S.M) (S.p ^ c) (alMat S c) := by
  have h10 : (S.M : ℤ) ∣ sLift S 1 0 := dvd_one_zero_of_redZ_eq_one (redZ_sLift_M S)
  have h11 : ((S.p ^ S.L : ℕ) : ℤ) ∣ sLift S 1 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [entry_of_redZ (redZ_sLift S)]; simp [sMat])
  have hcL : ((S.p ^ c : ℕ) : ℤ) ∣ ((S.p ^ S.L : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow _ hc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [alMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [alMat, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, add_zero]
    push_cast
    rw [mul_comm ((S.p : ℤ) ^ c)]
    exact mul_dvd_mul_right h10 _
  · simp only [alMat, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
    exact hcL.trans h11
  · rw [alMat, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.det_fin_two_of]
    push_cast; ring

theorem coe_alGL (c : ℕ) :
    ((alGL S c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = (alMat S c).map ((↑) : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alGL, scaleP, alMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `g` is an eigenform of `alGL S a`. -/
theorem exists_slash_alGL : ∃ μ : ℂ, μ ≠ 0 ∧ ⇑g.f ∣[(g.k : ℤ)] alGL S S.a = μ • ⇑g.f := by
  have hQ : 0 < S.p ^ S.a := pow_pos S.hp.pos _
  have hex : TauCeti.Nat.IsExactDivisor (S.p ^ S.a) g.q :=
    TauCeti.Nat.isExactDivisor_iff.mpr ⟨⟨S.M, S.hqM⟩, by
      rw [S.hqM, Nat.mul_div_cancel_left _ hQ]; exact S.coprime_pow_M S.a⟩
  have hW : IsAtkinLehnerMatrix g.q (S.p ^ S.a) (alMat S S.a) := by
    have := isAtkinLehnerMatrix_alMat S (c := S.a) (by unfold Setup.L; omega)
    rwa [← S.hqM] at this
  have hslash := slash_atkinLehnerGL_newform (toNewform g) (toNewform_χ g) hex hQ hW
  rw [coe_toNewform] at hslash
  have hGL : atkinLehnerGL hQ hW = alGL S S.a := Units.ext (by rw [coe_atkinLehnerGL, coe_alGL])
  rw [hGL] at hslash
  refine ⟨_, ?_, hslash⟩
  refine mul_ne_zero (inv_ne_zero (atkinLehnerNormalizer_ne_zero hex.ne_zero _)) ?_
  rcases (toNewform g).atkinLehnerSign_eq_one_or_neg_one (toNewform_χ g) hex with h | h <;>
    rw [h] <;> norm_num

/-- The Atkin–Lehner eigenvalue of `g` at `p^a` for the matrix `alGL S a`. -/
def alEig : ℂ := (exists_slash_alGL S).choose

/-- The Atkin–Lehner eigenvalue is nonzero. -/
theorem alEig_ne_zero : alEig S ≠ 0 := (exists_slash_alGL S).choose_spec.1

/-- `g ∣ alGL S a = alEig S • g`. -/
theorem slash_alGL : ⇑g.f ∣[(g.k : ℤ)] alGL S S.a = alEig S • ⇑g.f :=
  (exists_slash_alGL S).choose_spec.2

/-- `σ ≡ Z (mod M)` and `σ ∈ Γ₁(p^c)` locally (`σ₁₀ ≡ 0`, `σ₁₁ ≡ 1 (mod p^c)`). -/
def IsMLiftAt (c : ℕ) (Z : SL(2, ZMod S.M)) (σ : SL(2, ℤ)) : Prop :=
  redZ S.M σ = Z ∧ ((S.p : ℤ) ^ c ∣ σ 1 0) ∧ ((S.p : ℤ) ^ c ∣ σ 1 1 - 1)

/-- `σ ≡ Z (mod M)` and `σ ≡ 1 (mod p^L)`. -/
def IsMLift (Z : SL(2, ZMod S.M)) (σ : SL(2, ℤ)) : Prop :=
  redZ S.M σ = Z ∧ redZ (S.p ^ S.L) σ = 1

theorem isMLift_liftM (Y : SL(2, ZMod S.M)) : IsMLift S Y (liftM S Y) :=
  ⟨redZ_liftM S Y, redZ_liftM_p S Y⟩

open Classical in
/-- `X_p(b)`: the `x ∈ SL₂(ℤ/p^a)` with `gcd(x₁₀, p^a) = p^b`. -/
def pCell (b : ℕ) : Finset (SL(2, ZMod (S.p ^ S.a))) :=
  Finset.univ.filter (fun x => Nat.gcd (x 1 0).val (S.p ^ S.a) = S.p ^ b)

open Classical in
/-- `X_M(c')`: the `Y ∈ SL₂(ℤ/M)` with `gcd(Y₁₀, M) = c'`. -/
def mCell (c' : ℕ) : Finset (SL(2, ZMod S.M)) :=
  Finset.univ.filter (fun Y => Nat.gcd (Y 1 0).val S.M = c')

theorem IsMLift.isMLiftAt {Z : SL(2, ZMod S.M)} {σ : SL(2, ℤ)} (h : IsMLift S Z σ) {c : ℕ}
    (hc : c ≤ S.L) : IsMLiftAt S c Z σ := by
  have hcL : (S.p : ℤ) ^ c ∣ (S.p : ℤ) ^ S.L := pow_dvd_pow _ hc
  have h10 := dvd_one_zero_of_redZ_eq_one h.2
  have h11 := dvd_one_one_sub_of_redZ_eq_one h.2
  push_cast at h10 h11
  exact ⟨h.1, hcL.trans h10, hcL.trans h11⟩

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
