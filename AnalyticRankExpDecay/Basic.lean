/- The definitions `RamanujanPetersson.coeff`, `RamanujanPetersson.IsHeckeEigenformAt` and the
statement `RamanujanPetersson` are adapted from AxiomMath/RamanujanPetersson
(`Challenge/Basic.lean`, commit dd91d58). -/

module

public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Holomorphic newforms, quadratic twists and the rank tail

The objects in terms of which the main theorems are stated, defined from Mathlib alone: the
Ramanujan–Petersson bound (Deligne), which is the hypothesis of the main theorems, the cusp
spaces `S_k(q)` on `Γ₀(q)`, fundamental discriminants and the Kronecker symbol `χ_Δ`, the Petersson
product and normalized primitive Hecke eigenforms (newforms), the twist family `𝓕(D)`, the
normalized Hecke eigenvalues `λ_f(n)` and the unitarily normalized `L`-function `L(s, f)`, the
quadratic twist `f ⊗ χ_Δ` and its `L`-function, the analytic rank `r_{f,Δ}`, the tail count
`F_f(D, R)` and the rate `c_rank = 2⁻³¹ 3⁻²`.

## Main definitions

* `RamanujanPetersson`: Deligne's bound `|a_p| ≤ 2 p^((k-1)/2)` for normalized Hecke eigenforms of
  weight `k ≥ 2` on `Γ₀(N)` and primes `p ∤ N`, as a `Prop`, with `RamanujanPetersson.coeff` and
  `RamanujanPetersson.IsHeckeEigenformAt`. The theorem is proved, with the same statement
  (`RamanujanPeterssonGeneral.ramanujan_petersson`), in
  <https://github.com/AxiomMath/RamanujanPetersson> (commit `dd91d58`), a development on another
  version of Lean and Mathlib that cannot be imported here.
* `cuspSpace`, `IsFundamental`, `kroneckerLocal`, `quadraticCharacter`: `S_k(q)`, fundamental
  discriminants and `χ_Δ`.
* `petersson`, `IsNewForm`, `IsHeckeEigenform`, `HolomorphicNewform`: newforms.
* `twistFamily`: `𝓕(D) = {Δ : Fund(Δ), D ≤ |Δ| ≤ 2D}`.
* `weight`, `level`, `normalizedHeckeCoeff`, `unitaryL`: `k_f`, `q_f`, `λ_f(n)` and `L(s, f)`.
* `IsQuadraticTwist`, `primitiveTwist`, `twistL`: `f ⊗ χ_Δ` and `L(s, f ⊗ χ_Δ)`.
* `analyticRank`, `rankCountGE`, `rankDecayRate`: `r_{f,Δ}`, `F_f(D, R)` and `c_rank`.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307.
-/

@[expose] public section

namespace AnalyticRankExpDecay.RamanujanPetersson

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- The `n`-th `q`-expansion coefficient of a cusp form of level `Γ₀(N)` (cusp width `1`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- `f` is an eigenform of the Hecke operator `T_p` with eigenvalue `c`, stated on
`q`-expansions: `a_{pn} + p^(k-1) a_{n/p} = c aₙ` for all `n`, the second term only when
`p ∣ n` (the action of `T_p` on `S_k(Γ₀(N))` for `p ∤ N`). -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

end AnalyticRankExpDecay.RamanujanPetersson

namespace AnalyticRankExpDecay

open ModularForm UpperHalfPlane CongruenceSubgroup AnalyticRankExpDecay.RamanujanPetersson

/-- **The Ramanujan–Petersson conjecture** (Deligne 1974) for normalized Hecke eigenforms of
weight `k ≥ 2` and level `Γ₀(N)`: `|a_p| ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`. -/
def RamanujanPetersson : Prop :=
  ∀ (N : ℕ) [NeZero N] (k : ℤ) (_hk : 2 ≤ k)
    (f : CuspForm (Gamma0 N) k) (_h₁ : coeff f 1 = 1)
    (_heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt f p c),
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

end AnalyticRankExpDecay

open scoped Real ModularForm MatrixGroups

namespace AnalyticRankExpDecay

/-- `S_k(q)`: weight-`k` cusp forms with trivial character on `Γ₀(q)`. -/
abbrev cuspSpace (q k : ℕ) :=
  CuspForm ((CongruenceSubgroup.Gamma0 q).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (k : ℤ)

/-- `Fund(Δ)`: `Δ` is a fundamental discriminant (the convention includes `Δ = 1`). -/
def IsFundamental (Delta : Int) : Prop :=
  (Delta ≠ 0 ∧ Squarefree Delta ∧ Delta % 4 = 1) ∨
    ∃ m : Int, m ≠ 0 ∧ Squarefree m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Delta = 4 * m

open scoped Classical in
/-- The local value of the Kronecker symbol `(Δ / p)` at a prime `p`. -/
noncomputable def kroneckerLocal (Delta : Int) (p : ℕ) : Complex :=
  if p = 2 then
    (if Delta % 2 = 0 then 0
      else if Delta % 8 = 1 ∨ Delta % 8 = 7 then 1 else -1)
  else
    (if (p : Int) ∣ Delta then 0
      else if IsSquare ((Delta : ZMod p)) then 1 else -1)

/-- The Kronecker symbol `χ_Δ(n) = (Δ / n)`, defined from prime factorizations. -/
noncomputable def quadraticCharacter (Delta : Int) (n : Int) : Complex :=
  if n = 0 then (if |Delta| = 1 then 1 else 0)
  else
    (if n < 0 ∧ Delta < 0 then -1 else 1) *
      n.natAbs.factorization.prod (fun p a => kroneckerLocal Delta p ^ a)

/-! ### Newforms -/

/-- The dilation `τ ↦ h (d τ)` of a function on the upper half-plane by a natural number `d`
(junk value `0` if `d = 0`). -/
noncomputable def dilate (d : ℕ) (h : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  fun τ => if hd : 0 < d then
    h ⟨(d : ℂ) * (τ : ℂ), by
      have : ((d : ℂ) * (τ : ℂ)).im = (d : ℝ) * τ.im := by simp
      rw [this]; exact mul_pos (by exact_mod_cast hd) τ.im_pos⟩
  else 0

/-- The Petersson inner product `⟨f, g⟩` on `S_k(q)`: the integral of `conj f * g * y^k` against
the hyperbolic measure over a fundamental domain of `Γ₀(q)`, written as the sum over coset
representatives `γ` of `SL₂(ℤ)/Γ₀(q)` of the integrals over the standard fundamental domain
of `SL₂(ℤ)` of `(f ∣ γ⁻¹, g ∣ γ⁻¹)`. -/
noncomputable def petersson (q k : ℕ) (f g : cuspSpace q k) : ℂ :=
  ∑ᶠ γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 q,
    ∫ τ in ModularGroup.fd,
      UpperHalfPlane.petersson (k : ℤ)
        ((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)]
          (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out γ)⁻¹))
        ((g : UpperHalfPlane → ℂ) ∣[(k : ℤ)]
          (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out γ)⁻¹)) τ

/-- `f ∈ S_k(q)` is orthogonal (for the Petersson product) to all oldforms `h(dz)` with
`h ∈ S_k(M)`, `M` a proper positive divisor of `q`, `d` a positive divisor of `q / M`. -/
def IsNewForm (q k : ℕ) (f : cuspSpace q k) : Prop :=
  ∀ M : ℕ, 0 < M → M ∣ q → M < q → ∀ d : ℕ, 0 < d → d ∣ q / M →
    ∀ h : cuspSpace M k, ∀ g : cuspSpace q k,
      (g : UpperHalfPlane → ℂ) = dilate d (h : UpperHalfPlane → ℂ) →
        petersson q k f g = 0

/-- The `m`-th `q`-expansion coefficient of `T_n f` for `f ∈ S_k(q)` with trivial character,
in terms of the coefficients `a` of `f`:
`∑_{d ∣ (m,n), (d,q)=1} d^(k-1) a(mn/d²)`. For `n` sharing factors with `q` this is the
`U`-type operator at the primes dividing `q`. -/
noncomputable def heckeCoeff (q k n : ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ (Nat.gcd m n).divisors.filter (fun d => Nat.Coprime d q),
    (d : ℂ) ^ (k - 1) * a (m * n / d ^ 2)

/-- `f ∈ S_k(q)` is an eigenvector of every Hecke operator `T_n` (`n ≥ 1`, including those with
`(n, q) > 1`), the operator being described by its action on `q`-expansions. -/
def IsHeckeEigenform (q k : ℕ) (f : cuspSpace q k) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ lam : ℂ, ∀ m : ℕ, 1 ≤ m →
    heckeCoeff q k n (fun j => (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff j) m =
      lam * (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff m

/-- A normalized primitive Hecke eigenform `(q, k, f)`: `q ≥ 1`, `k ≥ 2` even, `f ∈ S_k(q)` in
the new subspace, a Hecke eigenvector for all Hecke operators, with first coefficient `1`. -/
structure HolomorphicNewform : Type where
  /-- the level -/
  q : ℕ
  /-- the weight -/
  k : ℕ
  /-- the cusp form -/
  f : cuspSpace q k
  one_le_q : 1 ≤ q
  two_le_k : 2 ≤ k
  even_k : Even k
  isNew : IsNewForm q k f
  isEigen : IsHeckeEigenform q k f
  normalized : (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff 1 = 1

/-! ### Twist family -/

open scoped Classical in
/-- `𝓕(D) = {Δ ∈ ℤ : Fund(Δ), D ≤ |Δ| ≤ 2D}`. -/
noncomputable def twistFamily (D : Real) : Finset Int :=
  (Finset.Icc (-⌊2 * D⌋) ⌊2 * D⌋).filter
    (fun Δ => IsFundamental Δ ∧ D ≤ |(Δ : Real)| ∧ |(Δ : Real)| ≤ 2 * D)

/-- The weight `k_f` of a holomorphic newform `f`. -/
def weight (f : HolomorphicNewform) : Nat := f.k

/-- The (primitive) level `q_f` of a holomorphic newform `f`. -/
def level (f : HolomorphicNewform) : Nat := f.q

/-- The point `i e^t` of the upper half-plane. -/
noncomputable def impExp (t : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk (Complex.I * (Real.exp t : ℂ))
    (by simpa [← Complex.ofReal_exp] using Real.exp_pos t)

/-- The normalized Hecke eigenvalue `λ_f(n) = Re(a_f(n)) n^{-(k_f-1)/2}` for `n ≥ 1`,
where `a_f(n)` is the coefficient of `e^{2πinz}` in `f`; and `λ_f(0) = 0`. -/
noncomputable def normalizedHeckeCoeff (f : HolomorphicNewform) (n : Nat) : Real :=
  if n = 0 then 0
  else
    ((UpperHalfPlane.qExpansion 1 (f.f : UpperHalfPlane → ℂ)).coeff n).re *
      (n : ℝ) ^ (-(((weight f : ℝ) - 1) / 2))

/-- The unitarily normalized L-function
`L(s,f) = (2π)^(s+(k-1)/2) / Γ(s+(k-1)/2) * ∫_ℝ f(i e^t) e^((s+(k-1)/2) t) dt`. -/
noncomputable def unitaryL (f : HolomorphicNewform) (s : Complex) : Complex :=
  let w : ℂ := s + (((weight f : ℂ) - 1) / 2)
  ((2 * Real.pi : ℂ) ^ w / Complex.Gamma w) *
    ∫ t : ℝ, (f.f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (w * (t : ℂ))

/-- `Twist(f, g, Δ)`: `k_g = k_f` and `λ_g(p) = λ_f(p) χ_Δ(p)` for every prime
`p ∤ 2 q_f q_g |Δ|`. -/
def IsQuadraticTwist (f g : HolomorphicNewform) (Delta : Int) : Prop :=
  weight g = weight f ∧
    ∀ p : ℕ, p.Prime → ¬ (p ∣ 2 * level f * level g * Delta.natAbs) →
      ((normalizedHeckeCoeff g p : ℝ) : ℂ) =
        ((normalizedHeckeCoeff f p : ℝ) : ℂ) * quadraticCharacter Delta (p : Int)

open Classical in
/-- `f ⊗ χ_Δ`: a chosen newform `g` with `IsQuadraticTwist f g Δ` if one exists,
and `f` otherwise. -/
noncomputable def primitiveTwist (f : HolomorphicNewform) (Delta : Int) : HolomorphicNewform :=
  if h : ∃ g : HolomorphicNewform, IsQuadraticTwist f g Delta then h.choose else f

/-- `L(s, f ⊗ χ_Δ)`: the unitary L-function of the primitive twist of `f` by `Δ`. -/
noncomputable def twistL (f : HolomorphicNewform) (Delta : Int) : Complex → Complex :=
  fun s => unitaryL (primitiveTwist f Delta) s

/-- `r_{f,Δ} = ord_{s=1/2} L(s, f ⊗ χ_Δ)`, as a natural number
(an infinite order is sent to `0` by `analyticOrderNatAt`). -/
noncomputable def analyticRank (f : HolomorphicNewform) (Delta : Int) : Nat :=
  analyticOrderNatAt (twistL f Delta) (1 / 2 : Complex)

open scoped Classical in
/-- `F_f(D,R) = #{Δ ∈ 𝓕(D) : r_{f,Δ} ≥ R}`. -/
noncomputable def rankCountGE (f : HolomorphicNewform) (D R : Real) : Nat :=
  ((twistFamily D).filter (fun Δ => R ≤ (analyticRank f Δ : Real))).card

/-- `c_rank := 2⁻³¹ · 3⁻²`. -/
noncomputable def rankDecayRate : ℝ := (2 : ℝ) ^ (-31 : ℤ) * (3 : ℝ) ^ (-2 : ℤ)

end AnalyticRankExpDecay
