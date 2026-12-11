module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import Mathlib.Tactic.TypeStar

/-!
# Derivative bounds for expansions of transfer profiles

Calculus for the transfer seminorm `𝓜(H) = sup |∂_t^h 𝒟_x^m H(t, x)|` (`transferSeminorm`),
where `𝒟 = logarithmicDerivative` acts in the second variable. The partial operators
`𝒟_x^m` of a jointly smooth function are jointly smooth, `𝒟_x^m` is linear on finite
combinations, and the Leibniz rule bounds `∂^n (b G)` on an open set. Together they bound the
derivatives of a finite expansion `H(s, y) = ∑ₐ bₐ(s) Kₐ(s, y)` whose coefficients depend on `s`
only and whose terms vanish outside a fixed interval in `s`.

## Main results

* `LogJet.contDiff_logPartial_iterate`: `(s, x) ↦ 𝒟_x^m F(s, x)` is smooth.
* `logarithmicDerivative_iterate_finsetSum`: `𝒟^m (∑ cᵢ gᵢ) = ∑ cᵢ 𝒟^m gᵢ`.
* `norm_iteratedDeriv_mul_le_of_isOpen`: the Leibniz bound on an open set.
* `norm_iteratedDeriv_expansion_le`: the derivative bound for a finite expansion.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

open Filter Finset Set

open scoped ContDiff Topology

namespace AnalyticRankExpDecay

/-- For a jointly smooth `H`, the slice `s ↦ 𝒟_x^m H(s, ·)(x)` is smooth. -/
theorem logarithmicDerivative_iterate_slice_contDiff {H : ℝ → ℝ → ℂ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2)) (m : ℕ) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (logarithmicDerivative^[m] (H s)) x) :=
  (LogJet.contDiff_logPartial_iterate hH m).comp
    (contDiff_id.prodMk contDiff_const)

/-- The iterated logarithmic derivative is linear on finite combinations of smooth functions. -/
theorem logarithmicDerivative_iterate_finsetSum {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (g : ι → ℝ → ℂ) (hg : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (g i)) (m : ℕ) (x : ℝ) :
    (logarithmicDerivative^[m] (fun y => ∑ i ∈ I, c i * g i y)) x =
      ∑ i ∈ I, c i * (logarithmicDerivative^[m] (g i)) x := by
  induction m generalizing g x with
  | zero => rfl
  | succ m ih =>
    have heq : logarithmicDerivative (fun y => ∑ i ∈ I, c i * g i y) =
        fun y => ∑ i ∈ I, c i * logarithmicDerivative (g i) y := by
      funext y
      simp only [logarithmicDerivative]
      rw [deriv_fun_sum (fun i hi => ((hg i hi).differentiable (by simp) y).const_mul (c i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [deriv_const_mul _ ((hg i hi).differentiable (by simp) y)]
      ring
    rw [Function.iterate_succ_apply, heq,
      ih (fun i => logarithmicDerivative (g i))
        (fun i hi => LogJet.logarithmicDerivative_contDiff (hg i hi))]
    simp only [Function.iterate_succ_apply]

/-- Leibniz bound for iterated derivatives of a product of functions smooth on an open set. -/
theorem norm_iteratedDeriv_mul_le_of_isOpen {U : Set ℝ} (hU : IsOpen U) {b G : ℝ → ℂ}
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) {t : ℝ} (ht : t ∈ U)
    (n : ℕ) :
    ‖iteratedDeriv n (fun s => b s * G s) t‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedDeriv i b t‖ * ‖iteratedDeriv (n - i) G t‖ := by
  have hl := norm_iteratedFDerivWithin_mul_le hb hG hU.uniqueDiffOn ht (n := n)
    (by exact_mod_cast le_top)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hl
  have e1 : iteratedDerivWithin n (fun y => b y * G y) U t =
      iteratedDeriv n (fun y => b y * G y) t :=
    iteratedDerivWithin_of_isOpen hU ht
  have e2 : ∀ i, iteratedDerivWithin i b U t = iteratedDeriv i b t := fun i =>
    iteratedDerivWithin_of_isOpen hU ht
  have e3 : ∀ i, iteratedDerivWithin i G U t = iteratedDeriv i G t := fun i =>
    iteratedDerivWithin_of_isOpen hU ht
  simpa only [e1, e2, e3] using hl

/-- Derivative bound for a finite expansion `H(s, y) = ∑ₐ bₐ(s) Kₐ(s, y)`.

The `Kₐ` are jointly smooth and vanish for `s ∉ (a_e, a_f)`; the coefficients `bₐ` are smooth on
an open set `U ⊇ [a_e, a_f]`, with `|∂^k bₐ| ≤ βₐₖ` on `[a_e, a_f]` (`k ≤ h`); and every
`|∂_t^k 𝒟_x^m Kₐ(t, x)| ≤ Mₐ` (`k ≤ h`). Then
`|∂_t^h 𝒟_x^m H(t, x)| ≤ ∑ₐ ∑_{i ≤ h} C(h, i) βₐᵢ Mₐ` for every `t`. -/
theorem norm_iteratedDeriv_expansion_le {ι : Type*} (I : Finset ι) {ae af : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc ae af ⊆ U) (H : ℝ → ℝ → ℂ) (K : ι → ℝ → ℝ → ℂ)
    (b : ι → ℝ → ℂ) (hexp : ∀ s y, H s y = ∑ a ∈ I, b a s * K a s y)
    (hK : ∀ a ∈ I, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K a p.1 p.2))
    (hKv : ∀ a ∈ I, ∀ s, s ∉ Ioo ae af → ∀ y, K a s y = 0)
    (hb : ∀ a ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (b a) U) (h m : ℕ) (x : ℝ)
    (β : ι → ℕ → ℝ) (hβ0 : ∀ a ∈ I, ∀ k, 0 ≤ β a k)
    (hβ : ∀ a ∈ I, ∀ k ≤ h, ∀ t ∈ Icc ae af, ‖iteratedDeriv k (b a) t‖ ≤ β a k)
    (M : ι → ℝ) (hM0 : ∀ a ∈ I, 0 ≤ M a)
    (hM : ∀ a ∈ I, ∀ k ≤ h, ∀ t,
      ‖iteratedDeriv k (fun s => (logarithmicDerivative^[m] (K a s)) x) t‖ ≤ M a)
    (t : ℝ) :
    ‖iteratedDeriv h (fun s => (logarithmicDerivative^[m] (H s)) x) t‖ ≤
      ∑ a ∈ I, ∑ i ∈ Finset.range (h + 1), (h.choose i : ℝ) * β a i * M a := by
  set G : ι → ℝ → ℂ := fun a s => (logarithmicDerivative^[m] (K a s)) x with hGdef
  have hGs : ∀ a ∈ I, ContDiff ℝ (⊤ : ℕ∞) (G a) := fun a ha =>
    logarithmicDerivative_iterate_slice_contDiff (hK a ha) m x
  have hslice : (fun s => (logarithmicDerivative^[m] (H s)) x) =
      fun s => ∑ a ∈ I, b a s * G a s := by
    funext s
    rw [show H s = fun y => ∑ a ∈ I, b a s * K a s y from funext (hexp s)]
    exact logarithmicDerivative_iterate_finsetSum I (fun a => b a s) (fun a => K a s)
      (fun a ha => (hK a ha).comp (contDiff_const.prodMk contDiff_id)) m x
  have hnonneg : 0 ≤ ∑ a ∈ I, ∑ i ∈ Finset.range (h + 1), (h.choose i : ℝ) * β a i * M a :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hβ0 a ha i)) (hM0 a ha)
  rw [hslice]
  by_cases ht : t ∈ Icc ae af
  · have htU : t ∈ U := hIU ht
    have hcd : ∀ a ∈ I, ContDiffAt ℝ (h : ℕ) (fun s => b a s * G a s) t := fun a ha =>
      (((hb a ha).contDiffAt (hU.mem_nhds htU)).mul
        ((hGs a ha).contDiffAt)).of_le (by exact_mod_cast le_top)
    have hsum : (fun s => ∑ a ∈ I, b a s * G a s) = ∑ a ∈ I, fun s => b a s * G a s := by
      funext s
      simp
    rw [hsum, iteratedDeriv_sum hcd]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    refine (norm_iteratedDeriv_mul_le_of_isOpen hU (hb a ha) (hGs a ha).contDiffOn htU h).trans
      (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hβ a ha i hi' t ht) (Nat.cast_nonneg _))
      (hM a ha (h - i) (Nat.sub_le h i) t) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hβ0 a ha i))
  · have hev : (fun s => ∑ a ∈ I, b a s * G a s) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      have hout : ∀ s, s ∉ Icc ae af → s ∉ Ioo ae af := fun s hs hs' =>
        hs ⟨hs'.1.le, hs'.2.le⟩
      have hopen : IsOpen (Icc ae af)ᶜ := isClosed_Icc.isOpen_compl
      filter_upwards [hopen.mem_nhds ht] with s hs
      refine Finset.sum_eq_zero fun a ha => ?_
      have hz : K a s = fun _ => (0 : ℂ) := funext (hKv a ha s (hout s hs))
      simp only [hGdef, hz, LogJet.logarithmicDerivative_iterate_const]
      split_ifs <;> simp
    rw [hev.iteratedDeriv_eq]
    simpa using hnonneg

end AnalyticRankExpDecay

end
