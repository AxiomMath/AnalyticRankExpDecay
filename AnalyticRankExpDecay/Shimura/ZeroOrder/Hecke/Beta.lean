module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Sum

import AnalyticRankExpDecay.Twists.AtkinLi.NewformCoefficients

/-!
# The grouped coefficients `β(c₀, n)`

`β(c₀, n) = ∑_{r : cuspDen r = c₀} |slashCoeff g (rep r) n|²` is the `n`-th coefficient of the
grouped cusp Rankin–Selberg series, `cuspRS g c₀ s = ∑_n β(c₀, n) n^{-s}`. Since `cuspPerm` permutes
each group, the Hecke relation at the cusps gives the multiplicativity of `β` in the indices prime
to `q`: `β(c₀, n' m) = |a(n')|² β(c₀, m)` for `n'` prime to `q m`.

## Main definitions

* `cuspSet`: the cusp classes of denominator `c₀`.
* `beta`: the grouped coefficients `β(c₀, n)`.

## Main results

* `cuspRS_eq`: `cuspRS` as a sum of `LSeries` over `cuspSet`.
* `beta_prime_pow_mul`: `β(c₀, ℓ^j m) = |a(ℓ^j)|² β(c₀, m)` for a prime `ℓ ∤ q m`.
* `beta_coprime_mul`: `β(c₀, n' m) = |a(n')|² β(c₀, m)` for `n'` prime to `q m`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.RankinSelberg
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- The `Fintype` instance used by `cuspRS`. -/
abbrev cuspFintype (g : HolomorphicNewform) :
    Fintype (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :=
  @Fintype.ofFinite _ (@Finite.of_surjective _ _ (finite_finiteQuotGammaN g.q) _
    (QuotientGroup.mk_surjective))

/-- The classes of denominator `c₀`. -/
def cuspSet (g : HolomorphicNewform) (c₀ : ℕ) :
    Finset (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :=
  haveI := cuspFintype g
  (Finset.univ : Finset (finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q)).filter
    (fun r => Nat.gcd ((cuspRepSL2 r)⁻¹ 1 0).natAbs g.q = c₀)

theorem mem_cuspSet (g : HolomorphicNewform) {c₀ : ℕ}
    {r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q} :
    r ∈ cuspSet g c₀ ↔ cuspDen g (cuspRepSL2 r) = c₀ := by
  simp [cuspSet, cuspDen]

/-- `cuspRS g c₀` as a sum of `LSeries` over the cusp classes of denominator `c₀`. -/
theorem cuspRS_eq (g : HolomorphicNewform) (c₀ : ℕ) (s : ℂ) :
    cuspRS g c₀ s = ∑ r ∈ cuspSet g c₀,
      LSeries (fun n : ℕ => ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)) s := rfl

/-- `β(c₀, n)`. -/
def beta (g : HolomorphicNewform) (c₀ n : ℕ) : ℂ :=
  ∑ r ∈ cuspSet g c₀, ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)

/-- Sums over the classes of denominator `c₀` are invariant under `cuspPerm w`. -/
theorem sum_cuspPerm (g : HolomorphicNewform) (w : (ZMod g.q)ˣ) (c₀ : ℕ)
    (F : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q → ℂ) :
    ∑ r ∈ cuspSet g c₀, F (cuspPerm g w r) = ∑ r ∈ cuspSet g c₀, F r := by
  refine Finset.sum_nbij' (cuspPerm g w) (cuspPerm g w⁻¹) (fun r hr => ?_) (fun r hr => ?_)
    (fun r _ => cuspPerm_cuspPerm g w r) (fun r _ => by
      have := cuspPerm_cuspPerm g w⁻¹ r; rwa [inv_inv] at this) (fun r _ => rfl)
  · rw [mem_cuspSet] at hr ⊢; rw [cuspDen_cuspPerm, hr]
  · rw [mem_cuspSet] at hr ⊢; rw [cuspDen_cuspPerm, hr]

/-- `β(c₀, ℓ^j m) = |a(ℓ^j)|² β(c₀, m)` for a prime `ℓ ∤ q m`. -/
theorem beta_prime_pow_mul (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ g.q)
    (c₀ j : ℕ) {m : ℕ} (hm : ¬ ℓ ∣ m) :
    beta g c₀ (ℓ ^ j * m) = ((‖aCoef g (ℓ ^ j)‖ ^ 2 : ℝ) : ℂ) * beta g c₀ m := by
  set w := (unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq))⁻¹ ^ j
  have hterm : ∀ r, ((‖slashCoeff g (cuspRepSL2 r) (ℓ ^ j * m)‖ ^ 2 : ℝ) : ℂ) =
      ((‖aCoef g (ℓ ^ j)‖ ^ 2 : ℝ) : ℂ) *
        ((‖slashCoeff g (cuspRepSL2 (cuspPerm g w r)) m‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [slashCoeff_eq_slashCoeffMod, slashCoeffMod_prime_pow_mul g hℓ hℓq j _ m hm, norm_mul]
    have h := norm_slashCoeff_eq_of_cuspClass_eq g (cuspClass_cuspRepSL2 g (cuspPerm g w r)).symm m
    rw [show cuspPerm g w r = cuspClass g (lift g (conjD w (reductionHom g (cuspRepSL2 r)))) from
        rfl] at h ⊢
    rw [h]
    simp only [slashCoeffMod]
    push_cast
    ring
  rw [beta, Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.mul_sum,
    sum_cuspPerm g w c₀ (fun r => ((‖slashCoeff g (cuspRepSL2 r) m‖ ^ 2 : ℝ) : ℂ))]
  rfl

/-- **Multiplicativity of `β` away from `q`**: `β(c₀, n' m) = |a(n')|² β(c₀, m)` for `n'` prime to
`q m`. -/
theorem beta_coprime_mul (g : HolomorphicNewform) (c₀ : ℕ) :
    ∀ n : ℕ, Nat.Coprime n g.q → ∀ m : ℕ, Nat.Coprime n m →
      beta g c₀ (n * m) = ((‖aCoef g n‖ ^ 2 : ℝ) : ℂ) * beta g c₀ m := by
  intro n
  induction n using Nat.recOnPrimePow with
  | zero =>
    intro _ m _
    have ha0 : aCoef g 0 = 0 := qExpansion_coeff_zero_cuspSpace g.f
    have hb0 : beta g c₀ 0 = 0 := by
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have : slashCoeff g (cuspRepSL2 r) 0 = 0 :=
        CuspFormClass.qExpansion_coeff_zero (gammaSlashCusp (rsForm g) (cuspRepSL2 r)) (q_pos g)
          (q_mem_strictPeriods g)
      simp [this]
    rw [zero_mul, hb0, ha0]; simp
  | one => intro _ m _; simp [aCoef_one]
  | prime_pow_mul a p e hp hpa he ih =>
    intro hq m hm
    have hpq : ¬ p ∣ g.q := by
      intro h; exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') a) hq) h)
    have hpm : ¬ p ∣ a * m := by
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact hpa h
      · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') a) hm) h)
    rw [mul_assoc, beta_prime_pow_mul g hp hpq c₀ e hpm,
      ih (Nat.Coprime.coprime_dvd_left (dvd_mul_left a _) hq) m
        (Nat.Coprime.coprime_dvd_left (dvd_mul_left a _) hm)]
    have hcoef := coeff_pow_mul_of_not_dvd g hp e hpa
    simp only [aCoef] at hcoef ⊢
    rw [hcoef, norm_mul, mul_pow]
    push_cast
    ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
