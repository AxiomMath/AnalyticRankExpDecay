module


import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import AnalyticRankExpDecay.Count.Multiplicity.HadamardLogDerivative
import AnalyticRankExpDecay.Count.Multiplicity.PointwiseBound
import AnalyticRankExpDecay.Twists.AtkinLi.Reduction
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma
public import AnalyticRankExpDecay.Basic

/-!
# The analytic rank and the conductor

The logarithmic derivative of the completion at `3/2` splits into the conductor term
`(1/2) log q`, the Gamma factor and `L'/L(2)`. With `analyticRank_le_completion_logDeriv`,
`deriv_Gamma_div_Gamma_lt_log` and `twistL_logDeriv_two_lt` this gives
`r_{f,Δ} ≤ (3/4) log q_{f ⊗ χ_Δ} + (3/2) log ((k_f + 3)/2)`, and for `Δ ∈ 𝓕(D)` a bound by
`(3/2) log D` plus a constant depending on `f`.

## Main results

* `analyticRank_le_conductor`: the analytic rank in terms of the conductor of the twist.
* `analyticRank_le_log`: `r_{f,Δ} ≤ (3/2) log D + (3/4) log q_f + (3/2) log (k_f + 3)`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 12.1 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter
open scoped Topology

/-- The log-derivative of `z ↦ c^z` at `3/2` for a positive real `c`. -/
private lemma logDeriv_cpow_pos (c : ℝ) (hc : 0 < c) :
    logDeriv (fun z : ℂ => (c : ℂ) ^ z) (3 / 2 : ℂ) = (Real.log c : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hcp : (c : ℂ) ^ (3 / 2 : ℂ) ≠ 0 :=
    fun h => hc' ((Complex.cpow_eq_zero_iff (c : ℂ) (3 / 2 : ℂ)).1 h).1
  have hd : deriv (fun z : ℂ => (c : ℂ) ^ z) (3 / 2 : ℂ) =
      Complex.log (c : ℂ) * (c : ℂ) ^ (3 / 2 : ℂ) := by
    have h := Complex.deriv_const_cpow (f := fun z : ℂ => z) (x := (3 / 2 : ℂ))
      (by fun_prop) (c := (c : ℂ))
    simp at h ⊢
  unfold logDeriv
  change deriv (fun z : ℂ => (c : ℂ) ^ z) (3 / 2 : ℂ) / (c : ℂ) ^ (3 / 2 : ℂ) = (Real.log c : ℂ)
  rw [hd]
  field_simp [hcp]
  rw [← Complex.ofReal_log (le_of_lt hc)]

/-- The log-derivative of `z ↦ Γ((k:ℂ)/2 + z)` at `3/2` is the digamma value. -/
private lemma logDeriv_Gamma_shift {k : ℕ} (hk : 2 ≤ k) :
    logDeriv (fun z : ℂ => Complex.Gamma (((k : ℂ) / 2) + z)) (3 / 2 : ℂ) =
      Complex.digamma (((k : ℂ) / 2) + (3 / 2 : ℂ)) := by
  have hg : HasDerivAt (fun z : ℂ => (((k : ℂ) / 2) + z)) (1 : ℂ) (3 / 2 : ℂ) := by
    exact (hasDerivAt_id (3 / 2 : ℂ)).const_add ((k : ℂ) / 2)
  have hno : ∀ m : ℕ, ((k : ℂ) / 2) + (3 / 2 : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hre : (0 : ℝ) < (((k : ℂ) / 2) + (3 / 2 : ℂ)).re := by
      have harg : (((k : ℂ) / 2) + (3 / 2 : ℂ)).re = (k : ℝ) / 2 + 3 / 2 := by simp
      rw [harg]
      linarith
    rw [hm] at hre
    have hneg : ((-(m : ℂ) : ℂ).re) = -((m : ℝ)) := by simp
    rw [hneg] at hre
    linarith
  have hld := HasDerivAt.logDeriv_Gamma hg hno
  simpa using hld

/-- The complex derivative of `Γ` at a positive real point is the real derivative, lifted. -/
private lemma deriv_Gamma_ofReal (x : ℝ) (hx : 0 < x) :
    deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have hG : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) := by
    apply DifferentiableAt.hasDerivAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hre : (0 : ℝ) < (x : ℂ).re := by simpa using hx
    rw [hm] at hre
    have hmre : (((-(m : ℂ)) : ℂ).re) = -((m : ℝ)) := by simp
    rw [hmre] at hre
    linarith
  have h1 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (deriv Complex.Gamma (x : ℂ)) x := HasDerivAt.comp_ofReal hG
  have hRG : HasDerivAt Real.Gamma (deriv Real.Gamma x) x := by
    apply DifferentiableAt.hasDerivAt
    exact Real.differentiableAt_Gamma (fun m hm => by
      have hx' : 0 < x := hx
      rw [hm] at hx'
      have hnon : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
      linarith)
  have h2 : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    HasDerivAt.ofReal_comp hRG
  have heq : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) := by
    funext y
    exact Complex.Gamma_ofReal y
  have h1' : deriv (fun y : ℝ => Complex.Gamma (y : ℂ)) x = deriv Complex.Gamma (x : ℂ) := h1.deriv
  have h2' : deriv (fun y : ℝ => (Real.Gamma y : ℂ)) x = ((deriv Real.Gamma x : ℝ) : ℂ) := h2.deriv
  rw [← h1', ← h2']
  rw [heq]

/-- The digamma value at a positive real point is the real log-derivative of `Γ`, lifted. -/
private lemma digamma_ofReal_eq (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  rw [Complex.digamma_def]
  unfold logDeriv
  change deriv Complex.Gamma (x : ℂ) / Complex.Gamma (x : ℂ) =
    ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)
  rw [deriv_Gamma_ofReal x hx]
  rw [Complex.Gamma_ofReal]
  rw [← Complex.ofReal_div]

/-- The log-derivative of the shifted twist `L`-function at `3/2` is `L'(2)/L(2)`. -/
private lemma logDeriv_twistL_shift (f : HolomorphicNewform) {Δ : ℤ} :
    logDeriv (fun z : ℂ => twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) =
      deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ) := by
  unfold logDeriv
  have hg : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) + z) (1 : ℂ) (3 / 2 : ℂ) := by
    exact (hasDerivAt_id (3 / 2 : ℂ)).const_add (1 / 2 : ℂ)
  have hFd : HasDerivAt (twistL f Δ) (deriv (twistL f Δ) ((1 / 2 : ℂ) + (3 / 2 : ℂ)))
      ((1 / 2 : ℂ) + (3 / 2 : ℂ)) :=
    (differentiable_twistL f Δ).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun z : ℂ => twistL f Δ (1 / 2 + z))
      (deriv (twistL f Δ) (2 : ℂ)) (3 / 2 : ℂ) := by
    have hc : HasDerivAt (fun z : ℂ => (twistL f Δ ∘ fun w : ℂ => (1 / 2 : ℂ) + w) z)
        (deriv (twistL f Δ) ((1 / 2 : ℂ) + (3 / 2 : ℂ)) * (1 : ℂ)) (3 / 2 : ℂ) :=
      HasDerivAt.comp (3 / 2 : ℂ) hFd hg
    convert hc using 1 <;> norm_num
  have hd : deriv (fun z : ℂ => twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) =
      deriv (twistL f Δ) (2 : ℂ) := hcomp.deriv
  change deriv (fun z : ℂ => twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) /
      twistL f Δ (1 / 2 + (3 / 2 : ℂ)) = deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)
  rw [hd]
  congr 1
  norm_num

/-- The log-derivative identity for the completion at `3/2` when `L(2, f ⊗ χ_Δ) ≠ 0`. -/
private lemma completion_logDeriv_eq (f : HolomorphicNewform) {Δ : ℤ}
    (hL : twistL f Δ (2 : ℂ) ≠ 0) :
    (deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Δ (3 / 2 : ℂ)).re =
      (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) - Real.log (2 * Real.pi) +
        (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ))).re +
        (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re := by
  let k : ℕ := weight f
  let N : ℕ := level (primitiveTwist f Δ)
  let c : ℝ := Real.sqrt (N : ℝ) / (2 * Real.pi)
  have hk2 : 2 ≤ weight f := f.two_le_k
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]
    exact_mod_cast (primitiveTwist f Δ).one_le_q
  have hcpos : 0 < c := by
    dsimp [c]
    exact div_pos (Real.sqrt_pos_of_pos hNpos) (Real.two_pi_pos)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hcpos)
  have hz32 : 0 < (((weight f : ℂ) / 2) + (3 / 2 : ℂ)).re := by
    have harg : (((weight f : ℂ) / 2) + (3 / 2 : ℂ)).re = (weight f : ℝ) / 2 + 3 / 2 := by simp
    rw [harg]
    have hw : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast hk2
    linarith
  -- the product formula on a neighborhood of 3/2
  have hΛG : (fun z : ℂ => primitiveCentralCompletion f Δ z) =ᶠ[𝓝 (3 / 2 : ℂ)]
      (fun z : ℂ =>
        ((c : ℂ) ^ z) *
          (Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + z)) := by
    have hopen : IsOpen {z : ℂ | 0 < (((weight f : ℂ) / 2) + z).re} := by
      exact isOpen_lt continuous_const
        (by fun_prop : Continuous fun z : ℂ => (((weight f : ℂ) / 2) + z).re)
    have hmem : {z : ℂ | 0 < (((weight f : ℂ) / 2) + z).re} ∈ 𝓝 (3 / 2 : ℂ) := hopen.mem_nhds hz32
    refine Filter.mem_of_superset hmem ?_
    intro z hz
    exact primitiveCentralCompletion_eq_gamma_mul_twistL f (z := z) (hz := hz)
  have hΛd : deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) =
      deriv (fun z : ℂ =>
        ((c : ℂ) ^ z) *
          (Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) := by
    simpa using hΛG.deriv_eq
  have hΛ32 : primitiveCentralCompletion f Δ (3 / 2 : ℂ) =
      ((c : ℂ) ^ (3 / 2 : ℂ)) *
        (Complex.Gamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) / Complex.Gamma ((weight f : ℂ) / 2)) *
        twistL f Δ (1 / 2 + (3 / 2 : ℂ)) := by
    rw [primitiveCentralCompletion_eq_gamma_mul_twistL f (z := (3 / 2 : ℂ))
        (hz := hz32)]
  -- nonzero conditions
  have hA0 : ((c : ℂ) ^ (3 / 2 : ℂ)) ≠ 0 :=
    fun h => hc' ((Complex.cpow_eq_zero_iff (c : ℂ) (3 / 2 : ℂ)).1 h).1
  have hΓk : Complex.Gamma ((weight f : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have hgr : (0 : ℝ) < ((weight f : ℂ) / 2).re := by
      have harg : ((weight f : ℂ) / 2).re = (weight f : ℝ) / 2 := by simp
      rw [harg]
      have hw : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast hk2
      linarith
    have hmre' : ((weight f : ℂ) / 2).re = -((m : ℝ)) := by
      calc ((weight f : ℂ) / 2).re = (-(m : ℂ) : ℂ).re := by rw [hm]
      _ = -((m : ℝ)) := by simp
    rw [hmre'] at hgr
    linarith
  have hΓk32 : Complex.Gamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    rw [hm] at hz32
    have hmre : (-(m : ℂ) : ℂ).re = -((m : ℝ)) := by simp
    rw [hmre] at hz32
    linarith
  have hC0 : twistL f Δ (1 / 2 + (3 / 2 : ℂ)) ≠ 0 := by
    have h : (1 / 2 + (3 / 2 : ℂ)) = (2 : ℂ) := by norm_num
    rw [h]
    exact hL
  have hB0 : Complex.Gamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) /
        Complex.Gamma ((weight f : ℂ) / 2) ≠ 0 := div_ne_zero hΓk32 hΓk
  -- differentiability
  have hAd : DifferentiableAt ℂ (fun z : ℂ => (c : ℂ) ^ z) (3 / 2 : ℂ) := by
    exact DifferentiableAt.const_cpow ((hasDerivAt_id (3 / 2 : ℂ)).differentiableAt) (Or.inl hc')
  have hGd1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (((weight f : ℂ) / 2) + z))
      (3 / 2 : ℂ) := by
    have hGdiff : DifferentiableAt ℂ Complex.Gamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      rw [hm] at hz32
      have hmre : (-(m : ℂ) : ℂ).re = -((m : ℝ)) := by simp
      rw [hmre] at hz32
      linarith
    have hlin : DifferentiableAt ℂ (fun z : ℂ => ((weight f : ℂ) / 2) + z) (3 / 2 : ℂ) :=
      ((hasDerivAt_id (3 / 2 : ℂ)).const_add ((weight f : ℂ) / 2)).differentiableAt
    change DifferentiableAt ℂ (Complex.Gamma ∘ fun z : ℂ => ((weight f : ℂ) / 2) + z) (3 / 2 : ℂ)
    exact DifferentiableAt.comp (3 / 2 : ℂ) hGdiff hlin
  have hBd : DifferentiableAt ℂ
      (fun z : ℂ => Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2))
      (3 / 2 : ℂ) := DifferentiableAt.div_const hGd1 (Complex.Gamma ((weight f : ℂ) / 2))
  have hCd : DifferentiableAt ℂ (fun z : ℂ => twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) + z) (3 / 2 : ℂ) :=
      ((hasDerivAt_id (3 / 2 : ℂ)).const_add (1 / 2 : ℂ)).differentiableAt
    change DifferentiableAt ℂ (twistL f Δ ∘ fun z : ℂ => (1 / 2 : ℂ) + z) (3 / 2 : ℂ)
    exact DifferentiableAt.comp (3 / 2 : ℂ) (differentiable_twistL f Δ).differentiableAt hlin
  -- log-derivative of each factor
  have hlgA : logDeriv (fun z : ℂ => (c : ℂ) ^ z) (3 / 2 : ℂ) = (Real.log c : ℂ) :=
    logDeriv_cpow_pos c hcpos
  have hlgB : logDeriv
      (fun z : ℂ => Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2))
      (3 / 2 : ℂ) = Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) := by
    rw [show (fun z : ℂ =>
        Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) =
        fun z : ℂ => Complex.Gamma (((weight f : ℂ) / 2) + z) *
            (Complex.Gamma ((weight f : ℂ) / 2))⁻¹ by
      funext z
      rw [div_eq_mul_inv]]
    rw [logDeriv_mul_const (3 / 2 : ℂ) (Complex.Gamma ((weight f : ℂ) / 2))⁻¹ (inv_ne_zero hΓk)]
    simpa [k] using logDeriv_Gamma_shift (hk := hk2)
  have hlgC : logDeriv (fun z : ℂ => twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) =
      deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ) := logDeriv_twistL_shift f
  -- assemble: logDeriv of the product
  have hlg : logDeriv (fun z : ℂ =>
        ((c : ℂ) ^ z) *
          (Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) =
      (Real.log c : ℂ) + Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) +
        (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)) := by
    let A : ℂ → ℂ := fun z => (c : ℂ) ^ z
    let B : ℂ → ℂ := fun z =>
      Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)
    let C : ℂ → ℂ := fun z => twistL f Δ (1 / 2 + z)
    have hBC0 : (B * C) (3 / 2 : ℂ) ≠ 0 := by
      simpa [B, C] using mul_ne_zero hB0 hC0
    have hBCd : DifferentiableAt ℂ (B * C) (3 / 2 : ℂ) := hBd.mul hCd
    have hA' : A (3 / 2 : ℂ) ≠ 0 := by simpa [A] using hA0
    have hABCd : DifferentiableAt ℂ (A * (B * C)) (3 / 2 : ℂ) := hAd.mul hBCd
    have h1 : logDeriv (A * (B * C)) (3 / 2 : ℂ) =
        logDeriv A (3 / 2 : ℂ) + logDeriv (B * C) (3 / 2 : ℂ) := by
      exact logDeriv_mul (3 / 2 : ℂ) hA' hBC0 hAd hBCd
    have h2 : logDeriv (B * C) (3 / 2 : ℂ) =
        logDeriv B (3 / 2 : ℂ) + logDeriv C (3 / 2 : ℂ) := by
      exact logDeriv_mul (3 / 2 : ℂ) hB0 hC0 hBd hCd
    have hAssoc : A * (B * C) = fun z : ℂ => A z * B z * C z := by
      funext z
      change A z * (B z * C z) = A z * B z * C z
      rw [mul_assoc]
    calc
      logDeriv (fun z : ℂ => A z * B z * C z) (3 / 2 : ℂ)
          = logDeriv (A * (B * C)) (3 / 2 : ℂ) := by simp [hAssoc]
      _ = logDeriv A (3 / 2 : ℂ) + logDeriv (B * C) (3 / 2 : ℂ) := h1
      _ = logDeriv A (3 / 2 : ℂ) + (logDeriv B (3 / 2 : ℂ) + logDeriv C (3 / 2 : ℂ)) := by rw [h2]
      _ = (Real.log c : ℂ) + (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) +
            (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ))) := by
            rw [hlgA, hlgB, hlgC]
      _ = (Real.log c : ℂ) + Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) +
            (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)) := by
            abel
  -- logDeriv Λ* = logDeriv G
  have hlogΛ : logDeriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) = logDeriv (fun z : ℂ =>
        ((c : ℂ) ^ z) *
          (Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) := by
    unfold logDeriv
    change deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Δ (3 / 2 : ℂ) =
      deriv (fun z : ℂ =>
        ((c : ℂ) ^ z) *
          (Complex.Gamma (((weight f : ℂ) / 2) + z) / Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + z)) (3 / 2 : ℂ) /
        (((c : ℂ) ^ (3 / 2 : ℂ)) *
          (Complex.Gamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ)) /
              Complex.Gamma ((weight f : ℂ) / 2)) *
          twistL f Δ (1 / 2 + (3 / 2 : ℂ)))
    rw [hΛd, hΛ32]
  -- take real parts
  have hre : (deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Δ (3 / 2 : ℂ)).re =
      (Real.log c : ℂ).re +
        (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ))).re +
        (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re := by
    change (logDeriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ)).re =
      (Real.log c : ℂ).re +
        (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ))).re +
        (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re
    rw [hlogΛ]
    rw [hlg]
    simp [Complex.add_re]
  have hcc : Real.log c = (1 / 2 : ℝ) * Real.log (N : ℝ) - Real.log (2 * Real.pi) := by
    dsimp [c]
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos_of_pos hNpos)) (ne_of_gt Real.two_pi_pos)]
    rw [Real.log_sqrt (le_of_lt hNpos)]
    ring
  rw [hre]
  rw [Complex.ofReal_re]
  rw [hcc]

/-- For every newform `f` and every integer `Δ`, the analytic rank satisfies
`r_{f,Δ} ≤ (3/4) log q_{f ⊗ χ_Δ} + (3/2) log ((k_f + 3) / 2)`, where `q_{f ⊗ χ_Δ}` is the level
of the primitive twist. -/
theorem analyticRank_le_conductor (hRP : RamanujanPetersson) (f : HolomorphicNewform) (Δ : ℤ) :
    (analyticRank f Δ : ℝ) ≤
      (3 / 4) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        (3 / 2) * Real.log (((weight f : ℝ) + 3) / 2) := by
  have hmain : (deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Δ (3 / 2 : ℂ)).re ≤
      (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        Real.log (((weight f : ℝ) + 3) / 2) := by
    by_cases hL : twistL f Δ (2 : ℂ) = 0
    · have hz32 : 0 < (((weight f : ℂ) / 2) + (3 / 2 : ℂ)).re := by
        have harg : (((weight f : ℂ) / 2) + (3 / 2 : ℂ)).re = (weight f : ℝ) / 2 + 3 / 2 := by simp
        rw [harg]
        have hw : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
        linarith
      have hΛ0 : primitiveCentralCompletion f Δ (3 / 2 : ℂ) = 0 := by
        rw [primitiveCentralCompletion_eq_gamma_mul_twistL f (z := (3 / 2 : ℂ))
            (hz := hz32)]
        have hc : twistL f Δ (1 / 2 + (3 / 2 : ℂ)) = 0 := by
          have h : (1 / 2 + (3 / 2 : ℂ)) = (2 : ℂ) := by norm_num
          rw [h, hL]
        rw [hc]
        ring
      have hX0 : (deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
            primitiveCentralCompletion f Δ (3 / 2 : ℂ)).re = 0 := by
        rw [hΛ0]
        simp
      rw [hX0]
      have hNpos : (1 : ℝ) ≤ (level (primitiveTwist f Δ) : ℝ) := by
        exact_mod_cast (primitiveTwist f Δ).one_le_q
      have hlogN : (0 : ℝ) ≤ Real.log (level (primitiveTwist f Δ) : ℝ) := Real.log_nonneg hNpos
      have hlogk : (0 : ℝ) ≤ Real.log (((weight f : ℝ) + 3) / 2) := by
        apply Real.log_nonneg
        have hw : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
        linarith
      nlinarith
    · rw [completion_logDeriv_eq f hL]
      have hdig : (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ))).re ≤
          Real.log (((weight f : ℝ) + 3) / 2) := by
        let x : ℝ := ((weight f : ℝ) + 3) / 2
        have hx : (0 : ℝ) < x := by
          dsimp [x]
          have hw : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
          linarith
        have harg : ((weight f : ℂ) / 2) + (3 / 2 : ℂ) = (x : ℂ) := by
          dsimp [x]
          push_cast
          ring
        have hdi := digamma_ofReal_eq x hx
        rw [harg, hdi]
        change (deriv Real.Gamma x / Real.Gamma x : ℝ) ≤ Real.log x
        exact le_of_lt (deriv_Gamma_div_Gamma_lt_log x hx)
      have hld : (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re ≤ Real.log (2 * Real.pi) := by
        have hlt := twistL_logDeriv_two_lt hRP f Δ
        exact le_trans (Complex.re_le_norm _) (le_of_lt hlt)
      calc
        (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) - Real.log (2 * Real.pi) +
            (Complex.digamma (((weight f : ℂ) / 2) + (3 / 2 : ℂ))).re +
            (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re
          ≤ (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) - Real.log (2 * Real.pi) +
              Real.log (((weight f : ℝ) + 3) / 2) +
              (deriv (twistL f Δ) (2 : ℂ) / twistL f Δ (2 : ℂ)).re := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) - Real.log (2 * Real.pi) +
              Real.log (((weight f : ℝ) + 3) / 2) + Real.log (2 * Real.pi) := by
              gcongr
        _ = (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
              Real.log (((weight f : ℝ) + 3) / 2) := by ring
  have hcm : (2 / 3 : ℝ) * (analyticRank f Δ : ℝ) ≤
      (deriv (primitiveCentralCompletion f Δ) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Δ (3 / 2 : ℂ)).re :=
    analyticRank_le_completion_logDeriv hRP f Δ
  have hle : (2 / 3 : ℝ) * (analyticRank f Δ : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        Real.log (((weight f : ℝ) + 3) / 2) := le_trans hcm hmain
  have h : (analyticRank f Δ : ℝ) ≤ (3 / 2 : ℝ) *
      ((1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        Real.log (((weight f : ℝ) + 3) / 2)) := by
    nlinarith
  calc
    (analyticRank f Δ : ℝ) ≤ (3 / 2 : ℝ) *
        ((1 / 2 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
          Real.log (((weight f : ℝ) + 3) / 2)) := h
    _ = (3 / 4 : ℝ) * Real.log (level (primitiveTwist f Δ) : ℝ) +
          (3 / 2 : ℝ) * Real.log (((weight f : ℝ) + 3) / 2) := by ring

/-- **Pointwise multiplicity bound.** For every real `D ≥ 3` and every `Δ ∈ 𝓕(D)`,
`r_{f,Δ} ≤ (3/2) log D + (3/4) log q_f + (3/2) log (k_f + 3)`. This is Lemma 12.1 of
*Exponential tails for analytic ranks of quadratic twists*. -/
theorem analyticRank_le_log (hRP : RamanujanPetersson) (f : HolomorphicNewform) {D : ℝ} (hD : 3 ≤ D)
    {Δ : ℤ} (hΔ : Δ ∈ twistFamily D) :
    (analyticRank f Δ : ℝ) ≤
      3 / 2 * Real.log D + 3 / 4 * Real.log (level f) + 3 / 2 * Real.log ((weight f : ℝ) + 3) := by
  classical
  -- `Δ ∈ 𝓕(D)` gives: Δ is fundamental and `D ≤ |Δ| ≤ 2D`
  have hprops := Finset.mem_filter.mp hΔ
  have hfund : IsFundamental Δ := hprops.2.1
  have habs2 : |(Δ : ℝ)| ≤ 2 * D := hprops.2.2.2
  have hDpos : 0 < D := by linarith [hD]
  have h2Dpos : 0 < 2 * D := by positivity
  -- the conductor-rank inequality
  have hrank := analyticRank_le_conductor hRP f Δ
  -- the conductor upper bound `N ≤ q |Δ|²` and positivity facts
  have hlv : level (primitiveTwist f Δ) ≤ level f * Δ.natAbs ^ 2 :=
    level_primitiveTwist_le f hfund
  have hqpos : 0 < (level f : ℝ) := by exact_mod_cast f.one_le_q
  have hq'pos : 0 < (level (primitiveTwist f Δ) : ℝ) := by
    exact_mod_cast (primitiveTwist f Δ).one_le_q
  have hd_ne0 : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hfund.ne_zero
  have hdpos : 0 < (Δ.natAbs : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd_ne0)
  have hd2pos : 0 < (Δ.natAbs : ℝ) ^ 2 := sq_pos_of_pos hdpos
  have hkw : 0 < (weight f : ℝ) + 3 := by
    have hk2 : 2 ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
    linarith
  have hk2pos : 0 < ((weight f : ℝ) + 3) / 2 := by positivity
  -- |Δ| ≤ 2D, as a real inequality on the absolute value
  have hdabs : (Δ.natAbs : ℝ) ≤ 2 * D := by
    -- `|(Δ : ℝ)| = (Δ.natAbs : ℝ)`
    simpa [Int.natCast_natAbs, Int.cast_abs] using (habs2 : |(Δ : ℝ)| ≤ 2 * D)
  -- log of the conductor bound
  have hlog_qd : Real.log (level (primitiveTwist f Δ) : ℝ) ≤
      Real.log ((level f * Δ.natAbs ^ 2 : ℕ) : ℝ) :=
    Real.log_le_log hq'pos (by exact_mod_cast hlv)
  have hlog_exp : Real.log ((level f * Δ.natAbs ^ 2 : ℕ) : ℝ) =
      Real.log (level f : ℝ) + 2 * Real.log (Δ.natAbs : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_mul (ne_of_gt hqpos) (ne_of_gt hd2pos), Real.log_pow]
    norm_num
  -- log (|Δ|) ≤ log (2D) = log 2 + log D
  have hlog_d : Real.log (Δ.natAbs : ℝ) ≤ Real.log (2 * D) :=
    Real.log_le_log hdpos hdabs
  have hlog_2D : Real.log (2 * D) = Real.log 2 + Real.log D := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  -- log ((k+3)/2) = log(k+3) − log 2
  have hlog_half : Real.log (((weight f : ℝ) + 3) / 2) =
      Real.log ((weight f : ℝ) + 3) - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hkw) (by norm_num : (2 : ℝ) ≠ 0)]
  -- assemble
  calc
    (analyticRank f Δ : ℝ) ≤ (3 / 4) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        (3 / 2) * Real.log (((weight f : ℝ) + 3) / 2) := hrank
    _ = (3 / 4) * Real.log (level (primitiveTwist f Δ) : ℝ) +
        (3 / 2) * (Real.log ((weight f : ℝ) + 3) - Real.log 2) := by
      rw [hlog_half]
    _ ≤ (3 / 4) * Real.log ((level f * Δ.natAbs ^ 2 : ℕ) : ℝ) +
        (3 / 2) * (Real.log ((weight f : ℝ) + 3) - Real.log 2) := by
      gcongr
    _ = (3 / 4) * (Real.log (level f : ℝ) + 2 * Real.log (Δ.natAbs : ℝ)) +
        (3 / 2) * (Real.log ((weight f : ℝ) + 3) - Real.log 2) := by
      rw [hlog_exp]
    _ ≤ (3 / 4) * (Real.log (level f : ℝ) + 2 * (Real.log 2 + Real.log D)) +
        (3 / 2) * (Real.log ((weight f : ℝ) + 3) - Real.log 2) := by
      have hmul : Real.log (Δ.natAbs : ℝ) ≤ Real.log 2 + Real.log D := by
        calc
          Real.log (Δ.natAbs : ℝ) ≤ Real.log (2 * D) := hlog_d
          _ = Real.log 2 + Real.log D := hlog_2D
      -- 3/4 * (a + 2 * log|Δ|) ≤ 3/4 * (a + 2*(log 2 + log D)) since log|Δ| ≤ log 2 + log D
      linarith [hmul]
    _ = 3 / 2 * Real.log D + 3 / 4 * Real.log (level f : ℝ) +
        3 / 2 * Real.log ((weight f : ℝ) + 3) := by
      ring

end AnalyticRankExpDecay

end
