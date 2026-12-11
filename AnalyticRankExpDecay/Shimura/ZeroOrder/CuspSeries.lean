module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.StripParseval
public import AnalyticRankExpDecay.NewForms.Gamma1

/-!
# The cusp Rankin–Selberg series `𝓛(c₀; s)` and the rank-one property

For a newform `g` of level `q`, the Rankin–Selberg series of `g` at a cusp `r` of `Γ(q)` is the
Dirichlet series `∑_n |a_r(n)|² n^{-s}` of the squared Fourier coefficients of `g ∣ σ_r`. Grouping
the cusps by their denominator `gcd(c_r, q) = c₀` gives `𝓛(c₀; s)` (`cuspRS`). The rank-one
property `CuspRSRankOne` says that `c₀ ↦ 𝓛(c₀; s)` is log-modular on the divisor lattice of `q`:
`𝓛(c₀) 𝓛(c₁) = 𝓛((c₀, c₁)) 𝓛([c₀, c₁])`, the factorization of the global Rankin–Selberg integral
into local ones. It is proved in `Reduction.lean` and used in `RankOne/Basic.lean`.

## Main definitions

* `AnalyticRankExpDecay.Shimura.RankinSelberg.rsForm`: `g.f` as a cusp form on `Γ₁(q)`.
* `cuspRS`: the grouped cusp Rankin–Selberg series `𝓛(c₀; s)`.
* `CuspRSRankOne`: the rank-one (local factorization) property of `c₀ ↦ 𝓛(c₀; s)`.
-/

@[expose] public noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup AnalyticRankExpDecay
open AnalyticRankExpDecay.ThetaRankinSelberg

namespace AnalyticRankExpDecay.Shimura.RankinSelberg

/-- `g.f` as a cusp form on `Γ₁(q)`. -/
abbrev rsForm (g : HolomorphicNewform) : CuspForm ((Gamma1 g.q).map (mapGL ℝ)) (g.k : ℤ) :=
  toGamma1 g.f

end AnalyticRankExpDecay.Shimura.RankinSelberg

namespace AnalyticRankExpDecay.Shimura.ZeroOrder

open AnalyticRankExpDecay
open AnalyticRankExpDecay.Shimura.RankinSelberg
open Classical in
/-- `𝓛(c₀; s)`: the Rankin–Selberg series of `f` summed over the cusps of `Γ(q)` of
denominator `gcd(c, q) = c₀`. -/
def cuspRS (g : HolomorphicNewform) (c₀ : ℕ) (s : ℂ) : ℂ :=
  haveI : Fintype (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :=
    @Fintype.ofFinite _ (@Finite.of_surjective _ _ (finite_finiteQuotGammaN g.q) _
      (QuotientGroup.mk_surjective))
  ∑ r ∈ (Finset.univ : Finset (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q)).filter
      (fun r => Nat.gcd ((cuspRepSL2 r)⁻¹ 1 0).natAbs g.q = c₀),
    LSeries (fun n : ℕ =>
      ((‖(UpperHalfPlane.qExpansion (g.q : ℝ)
          (gammaSlashCusp (rsForm g) (cuspRepSL2 r))).coeff n‖ ^ 2 : ℝ) : ℂ)) s

/-- Rank one (local factorization) of the grouped cusp Rankin–Selberg series. -/
def CuspRSRankOne (g : HolomorphicNewform) : Prop :=
  ∀ c₀ c₁ : ℕ, c₀ ∣ level g → c₁ ∣ level g → ∀ s : ℂ, (g.k : ℝ) < s.re →
    cuspRS g c₀ s * cuspRS g c₁ s = cuspRS g (Nat.gcd c₀ c₁) s * cuspRS g (Nat.lcm c₀ c₁) s

end AnalyticRankExpDecay.Shimura.ZeroOrder
