module

public import AnalyticRankExpDecay.Shimura.Defs
public import AnalyticRankExpDecay.Shimura.ZeroOrder.CuspSeries

import AnalyticRankExpDecay.Shimura.Integral
import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Basic
import AnalyticRankExpDecay.Shimura.ZeroOrder.RankOne.Basic
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Separate
import AnalyticRankExpDecay.Shimura.ZeroOrder.Zero

/-!
# Rank one of the cusp Rankin–Selberg data, and the zero of Shimura's function at `w = 0`

For a newform `g` of level `q`, the cusp coefficient array `β(c₀, n)` (`Hecke.beta`) separates at
every prime `p ∣ q`: at a prime `p ∥ q` by the Atkin–Lehner involution `W_p`
(`Local.primeSeparates_of_exact`), and at a prime with `p² ∣ q` through the twists of `g` by
characters of `p`-power conductor (`Twist.primeSeparates_of_sq_dvd`). Separation at every prime
makes `β` a product of local factors (`Local.cuspCoeffLocal_of_separates`), so the grouped cusp
Rankin–Selberg series have rank one (`Hecke.cuspRSRankOne_of_smooth`). By `Zero.lean` this gives
`G_g(0) = 0`, the residual point of Shimura's integral representation.

## Main results

* `AnalyticRankExpDecay.Shimura.ZeroOrder.Local.cuspRSRankOne`: `CuspRSRankOne g` for every newform `g`.
* `AnalyticRankExpDecay.Shimura.shimura_reg_zero`: for odd level, the regularized Shimura function
  `(w - 1)(w - 1/2) G_g(w)` has an entire continuation vanishing at `w = 0`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315.
-/

@[expose] public noncomputable section

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local

/-- **Rank one of the cusp Rankin–Selberg data** of every newform: every prime of the level
separates the cusp coefficient array. -/
theorem cuspRSRankOne (g : HolomorphicNewform) : CuspRSRankOne g := by
  refine Hecke.cuspRSRankOne_of_smooth g
    (cuspSmoothRankOne_of_local g (cuspCoeffLocal_of_separates g fun p hp => ?_))
  have hpp := Nat.prime_of_mem_primeFactors hp
  by_cases h2 : p ^ 2 ∣ level g
  · exact Twist.primeSeparates_of_sq_dvd g hpp h2
  · exact primeSeparates_of_exact g hpp (Nat.dvd_of_mem_primeFactors hp) h2

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local

namespace AnalyticRankExpDecay.Shimura

/-- **The regularized Shimura function vanishes at `w = 0`** for odd levels: the function
`(w - 1)(w - 1/2) G_g(w)` has an entire continuation `Gr` with `Gr 0 = 0` (equivalently,
`F_g = G_g / (1 - 4^{-w})` has no pole at `0`). This follows from the rank one of the cusp
Rankin–Selberg data (`ZeroOrder.eq_zero_of_thetaMultiplicative`). -/
theorem shimura_reg_zero (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (hodd : Odd (level g)) :
    ∃ Gr : ℂ → ℂ, Differentiable ℂ Gr ∧
      (∀ w : ℂ, 1 < w.re → Gr w = (w - 1) * (w - 1 / 2) * symSqImp2 g w) ∧ Gr 0 = 0 := by
  obtain ⟨Gr, hGd, hGe, -⟩ := shimura_reg hRP g
  exact ⟨Gr, hGd, hGe, ZeroOrder.eq_zero_of_thetaMultiplicative hRP g hodd
    (ZeroOrder.thetaMultiplicative_of_cuspRSRankOne g (ZeroOrder.Local.cuspRSRankOne g)) hGd hGe⟩

end AnalyticRankExpDecay.Shimura
