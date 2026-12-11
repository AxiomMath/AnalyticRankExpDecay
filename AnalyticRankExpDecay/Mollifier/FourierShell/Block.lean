module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.ContourMove
import AnalyticRankExpDecay.Mollifier.Expectations
import AnalyticRankExpDecay.Mollifier.FourierShell.Preliminaries
import AnalyticRankExpDecay.Mollifier.FrequencySum
import AnalyticRankExpDecay.Mollifier.LegsContinuation
import AnalyticRankExpDecay.Mollifier.LocalMasses
import AnalyticRankExpDecay.Mollifier.PoissonSeminorm
import AnalyticRankExpDecay.Mollifier.ProductParametrization
import AnalyticRankExpDecay.Mollifier.ShellMellinDecay
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.Mollifier.TransferMellin.Identity
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import Mathlib.Tactic.Lemma

/-!
# A single Fourier shell: the bound for `ℬ_{H₀,R}`

The block `ℬ_{H₀,R}(D; w,H₁,H₂,F)` collects the nonzero frequencies of the transfer expansion
whose height lies in the dyadic shell `H₀` and whose Fourier frequency lies in the shell `R`. We
write it as the transfer Mellin expression (`transferNonzeroBlock_eq_transferMellinExpression`),
move the outer line to `Re s = -1/2 + ε` (`transferMellinExpression_one_eq_shift`) and bound the
shifted integrand pointwise: the Mellin factors give `ε^{-73} 𝒜(F) 𝓜₁₂(H₁) 𝓜₁₂(H₂) R^{-3}`
times the height majorant, the shifted prefactor gives `H₀^{1/2+ε}`, and the remaining sum over
the frequencies `t` is the mean-square frequency sum (`frequencyPairSum_le`), bounded by
`L² √v 𝔅_{H₀}(v)` with the square-part mass `𝔅_{H₀}(v)`.

## Main results

* `norm_transferNonzeroBlock_le`:
  `|ℬ_{H₀,R}| ≤ C_g ε^{-73} 𝒜(F) 𝓜₁₂(H₁) 𝓜₁₂(H₂) L² R^{-3} H₀^{1/2+ε} ∑_v |w_v| √v 𝔅_{H₀}(v)`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-! ### One outer block `(v, b, d, e₁, ε)` -/

private lemma contDiff_conj_and_eq_zero {H2 : ℝ → ℂ} {N : ℝ} (hH2 : ContDiff ℝ (⊤ : ℕ∞) H2)
    (hH2s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (starRingEnd ℂ) (H2 x)) ∧
      ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → (starRingEnd ℂ) (H2 x) = 0 := by
  refine ⟨?_, fun x hx => by simp [hH2s x hx]⟩
  have := Complex.conjCLE.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) |>.comp hH2
  simpa [Function.comp_def] using this

private lemma norm_sign_char_le (t : ℕ) (m A : ℤ) (z : ℤ) :
    ‖(-1 : ℂ) ^ t * quadraticCharacter m A * (z : ℂ)‖ ≤ |(z : ℝ)| := by
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [Complex.norm_intCast]
  calc ‖quadraticCharacter m A‖ * |(z : ℝ)| ≤ 1 * |(z : ℝ)| :=
        mul_le_mul_of_nonneg_right (norm_quadraticCharacter_le_one m A) (abs_nonneg _)
    _ = _ := one_mul _

private lemma one_le_squareRootOfSquarePart_and_isFundamental {sgn : ℤ} {c t : ℕ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hc0 : 0 < c) (ht1 : 1 ≤ t) :
    1 ≤ squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) ∧
      IsFundamental (frequencyDiscriminant (sgn * (c : ℤ) * (t : ℤ) /
        ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) := by
  have hm0 : sgn * (c : ℤ) * (t : ℤ) ≠ 0 := by
    have : (t : ℤ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hs' : sgn ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (mul_ne_zero hs' hc') this
  exact ⟨squareRootOfSquarePart_pos _,
    isFundamental_frequencyDiscriminant (squarefree_div_sq_squareRootOfSquarePart hm0)⟩

/-- A sum of triple products bounded factor by factor; used for the sum over the frequencies
`t`. -/
private lemma sum_mul_mul_le_of_le (S : Finset ℕ) (q w l cc e8 tw : ℕ → ℝ) {WB RB PB : ℝ}
    (hWB : 0 ≤ WB) (hRB : 0 ≤ RB) (hq : ∀ t, q t ≤ cc t) (hw : ∀ t ∈ S, w t ≤ WB)
    (hl : ∀ t ∈ S, l t ≤ tw t * (RB * e8 t)) (hq0 : ∀ t, 0 ≤ q t) (hw0 : ∀ t, 0 ≤ w t)
    (hl0 : ∀ t, 0 ≤ l t) (hP : ∑ t ∈ S, cc t * e8 t * tw t ≤ PB) :
    ∑ t ∈ S, q t * w t * l t ≤ WB * RB * PB := by
  calc ∑ t ∈ S, q t * w t * l t ≤ ∑ t ∈ S, WB * RB * (cc t * e8 t * tw t) := by
        apply Finset.sum_le_sum
        intro t ht
        calc q t * w t * l t ≤ cc t * WB * (tw t * (RB * e8 t)) := by
              have hcc : 0 ≤ cc t := (hq0 t).trans (hq t)
              exact mul_le_mul (mul_le_mul (hq t) (hw t ht) (hw0 t) hcc) (hl t ht) (hl0 t)
                (mul_nonneg hcc hWB)
          _ = _ := by ring
    _ = WB * RB * ∑ t ∈ S, cc t * e8 t * tw t := by rw [Finset.mul_sum]
    _ ≤ WB * RB * PB := mul_le_mul_of_nonneg_left hP (mul_nonneg hWB hRB)

/-- The modulus of the shifted prefactor, with `J^{-1/L} ≤ 1` and `(Ab²)^{-ε} ≤ 1` discarded. -/
private lemma norm_shiftedPrefactor_le {D H0 eps : ℝ} (hD : Real.exp 16 ≤ D) (hH0pos : 0 < H0)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 32) {v b A J c e1 e2 : ℕ} (hv0 : 0 < v) (hb0 : 0 < b)
    (hA0 : 0 < A) (hJ0 : 0 < J) (hc0 : 0 < c) (he10 : 0 < e1) (he20 : 0 < e2)
    (hvJ : v * J = A * b ^ 2) (hee : e1 * e2 = J) {s w1 w2 : ℂ} (hsre : s.re = -1 / 2 + eps)
    (hw1re : w1.re = 1 / Real.log D) (hw2re : w2.re = 1 / Real.log D) (wv : ℂ) (x1 x2 : ℝ) :
    ‖(D : ℂ) * wv * (x1 : ℂ) * (x2 : ℂ) / (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ)) *
        (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * (((H0 / ((A : ℝ) * (b : ℝ) ^ 2) : ℝ)) : ℂ) ^ s‖ ≤
      D * H0 ^ (-1 / 2 + eps) * ‖wv‖ * |x1| * |x2| * Real.sqrt (v : ℝ) /
        (2 * (c : ℝ) * Real.sqrt (A : ℝ)) := by
  have hL : 16 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 16) hD
    simpa using h
  have hL0 : 0 < Real.log D := by linarith
  have heq : (D : ℂ) * wv * (x1 : ℂ) * (x2 : ℂ) /
        (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ)) *
        (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * (((H0 / ((A : ℝ) * (b : ℝ) ^ 2) : ℝ)) : ℂ) ^ s =
      (D : ℂ) * (wv * (x1 : ℂ) * (x2 : ℂ)) /
        (2 * (c : ℂ) * ((Real.sqrt ((A : ℝ) * (J : ℝ)) : ℝ) : ℂ)) *
        (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) *
        (((H0 / ((A : ℝ) * (b : ℝ) ^ 2) : ℝ)) : ℂ) ^ s := by ring
  rw [heq, norm_shifted_prefactor D H0 eps hD hH0pos v b A J c e1 e2 hv0
    hb0 hA0 hJ0 hc0 he10 he20 hvJ hee s w1 w2 _ hsre hw1re hw2re]
  have hnw : ‖wv * (x1 : ℂ) * (x2 : ℂ)‖ = ‖wv‖ * |x1| * |x2| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  rw [hnw]
  have hAb : (1 : ℝ) ≤ (A : ℝ) * (b : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA0
    have h2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hb0)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hJ1 : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ0
  have h1 : ((A : ℝ) * (b : ℝ) ^ 2) ^ (-eps) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hAb (by linarith)
  have hl0 : 0 < 1 / Real.log D := by positivity
  have h2 : (J : ℝ) ^ (-(1 / Real.log D)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith)
  have hbase : 0 ≤ D * H0 ^ (-1 / 2 + eps) * (‖wv‖ * |x1| * |x2|) *
      Real.sqrt (v : ℝ) / (2 * (c : ℝ) * Real.sqrt (A : ℝ)) := by
    have : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
    positivity
  have h0a : 0 ≤ ((A : ℝ) * (b : ℝ) ^ 2) ^ (-eps) := by positivity
  calc D * H0 ^ (-1 / 2 + eps) * (‖wv‖ * |x1| * |x2|) * Real.sqrt (v : ℝ) /
        (2 * (c : ℝ) * Real.sqrt (A : ℝ)) * ((A : ℝ) * (b : ℝ) ^ 2) ^ (-eps) *
        (J : ℝ) ^ (-(1 / Real.log D))
      ≤ D * H0 ^ (-1 / 2 + eps) * (‖wv‖ * |x1| * |x2|) * Real.sqrt (v : ℝ) /
        (2 * (c : ℝ) * Real.sqrt (A : ℝ)) * 1 * 1 := by gcongr
    _ = _ := by ring

/-- The pointwise bound in the heights for one outer block. -/
private lemma norm_outerBlockIntegrand_le (g : HolomorphicNewform) {CM CW Cres Cpair : ℝ}
    (hCM0 : 0 < CM) (hCW0 : 0 ≤ CW) (hCres0 : 0 ≤ Cres)
    (hM : ∀ (D N y : ℝ) (H : ℝ → ℂ), Real.exp 16 ≤ D → 1 ≤ N → N ≤ D ^ 2 →
      ContDiff ℝ (⊤ : ℕ∞) H → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H x = 0) →
      BddAbove {a : ℝ | ∃ m : ℕ, m ≤ 12 ∧ ∃ x : ℝ, 0 < x ∧
        a = ‖(logarithmicDerivative^[m] H) x‖} →
        ‖mellinTransform H (((1 / Real.log D : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          CM * numeratorSeminorm H * Real.log D * (1 + |y|) ^ (-12 : ℤ))
    (hW : ∀ (F : ℝ → ℂ) (R α : ℝ) (ε : ℤ) (s : ℂ),
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → (∃ j : ℕ, R = 2 ^ j) → 0 < α →
      (ε = -1 ∨ ε = 1) → -1 / 2 ≤ s.re → s.re ≤ 0 →
        ‖shellMellinKernel F R α ε s‖ ≤
          CW * poissonSeminorm F * R ^ (-4 : ℤ) * (1 + |s.im|) ^ (-12 : ℤ))
    (hres : ∀ (v b r : ℕ) (d : ℤ) (ε : ℝ) (z₁ z₂ : ℂ),
      Odd v → Odd b → 1 ≤ r → IsFundamental d → 0 < ε → ε ≤ 1 / 32 →
      1 / 2 + ε ≤ z₁.re → 1 / 2 + ε ≤ z₂.re →
        ‖squarefreeLegResidual g d (badPrimes g ∪ (v * b * r).primeFactors) z₁ z₂‖ ≤
          Cres * ε ^ (-(71 : ℤ)) * (8 : ℝ) ^ (v * b * r).primeFactors.card)
    (hpair : ∀ (v b c : ℕ) (T : ℝ) (sgn : ℤ) (ε : ℝ) (z₁ z₂ : ℂ),
      Odd v → Odd b → Odd c → Squarefree c → c ∣ b → 1 ≤ T → (sgn = 1 ∨ sgn = -1) →
      0 < ε → ε ≤ 1 / 8 →
      ε ≤ z₁.re - 1 / 2 → z₁.re - 1 / 2 ≤ 1 / 8 →
      ε ≤ z₂.re - 1 / 2 → z₂.re - 1 / 2 ≤ 1 / 8 →
        ∑ t ∈ Finset.Icc 1 ⌊T⌋₊,
            |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| *
              (8 : ℝ) ^ (v * b * squareRootOfSquarePart
                  (sgn * (c : ℤ) * (t : ℤ))).primeFactors.card *
              ‖twistL g
                    (frequencyDiscriminant
                      (sgn * (c : ℤ) * (t : ℤ) /
                        ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₁ *
                  twistL g
                    (frequencyDiscriminant
                      (sgn * (c : ℤ) * (t : ℤ) /
                        ((squareRootOfSquarePart (sgn * (c : ℤ) * (t : ℤ)) : ℤ) ^ 2))) z₂‖ ≤
          Cpair * ε ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ (v * b).primeFactors.card *
            ((1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2))
    (D N : ℝ) (jH : ℕ) (R eps : ℝ) (hD : Real.exp 16 ≤ D) (hN1 : 1 ≤ N) (hND : N ≤ D ^ 2)
    (jR : ℕ) (hRj : R = 2 ^ jR) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 32)
    (heps2 : eps + 1 / Real.log D ≤ 1 / 8) (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hH1 : ContDiff ℝ (⊤ : ℕ∞) H1) (hH1s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H1 x = 0)
    (hH2 : ContDiff ℝ (⊤ : ℕ∞) H2) (hH2s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (v b d e1 : ℕ) (sgn : ℤ) (hv : Odd v) (hb : Odd b) (hd : d ∣ natRadical b)
    (hvd : v ∣ outsideSquarepartRadical v b * d * b ^ 2)
    (he1 : e1 ∣ outsideSquarepartRadical v b * d * b ^ 2 / v) (hsgn : sgn = 1 ∨ sgn = -1) :
    let a0 := outsideSquarepartRadical v b
    let c := natRadical b / d
    let A := a0 * d
    let J := A * b ^ 2 / v
    let e2 := J / e1
    let T : ℝ := 8 * R * (c : ℝ) * 2 ^ jH / ((b : ℝ) ^ 2 * D)
    let σ : ℝ := -1 / 2 + eps
    let ℓ : ℝ := 1 / Real.log D
    let mF : ℕ → ℤ := fun t => sgn * (c : ℤ) * (t : ℤ)
    let rF : ℕ → ℕ := fun t => squareRootOfSquarePart (mF t)
    let ΛS : ℕ → ℂ → ℂ → ℂ := fun t z1 z2 => squarefreeLegContinuation g
      (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2)))
      (badPrimes g ∪ (v * b * rF t).primeFactors) z1 z2
    let α : ℕ → ℝ := fun t => (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * 2 ^ jH)
    let X : ℝ := 2 ^ jH / ((A : ℝ) * (b : ℝ) ^ 2)
    let M2f : ℝ → ℂ := fun x => (starRingEnd ℂ) (H2 x)
    let G : ℕ → ℂ → ℂ → ℂ → ℂ := fun t s w1 w2 =>
      mellinTransform H1 w1 * mellinTransform M2f w2 * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) *
        shellMellinKernel F R (α t) sgn s * ((X : ℂ) ^ s) * ΛS t (1 + s + w1) (1 + s + w2)
    let P : ℂ := ((D : ℂ) * w v * (normalizedHeckeCoeff g e1 : ℝ) *
        (normalizedHeckeCoeff g e2 : ℝ)) / (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ))
    let Q : ℕ → ℂ := fun t => (-1 : ℂ) ^ t * quadraticCharacter (mF t) (A : ℤ) *
        (squarefreeRamanujanFactor c t : ℂ)
    let lam1 : ℝ := |normalizedHeckeCoeff g e1|
    let lam2 : ℝ := |normalizedHeckeCoeff g e2|
    let ω : ℕ := (v * b).primeFactors.card
    let Pr : ℝ := D * (2 ^ jH : ℝ) ^ σ * ‖w v‖ * lam1 * lam2 * Real.sqrt (v : ℝ) /
        (2 * (c : ℝ) * Real.sqrt (A : ℝ))
    let Kb : ℝ := Pr * (CM * numeratorSeminorm H1 * Real.log D) *
        (CM * numeratorSeminorm H2 * Real.log D) * (CW * poissonSeminorm F * R ^ (-4 : ℤ)) *
        (Cres * eps ^ (-(71 : ℤ))) * (Cpair * eps ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ ω)
    1 ≤ T →
    ∀ τ y1 y2 : ℝ, ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖P * Q t‖ₑ *
      ‖G t ((σ : ℂ) + (τ : ℂ) * Complex.I) ((ℓ : ℂ) + (y1 : ℂ) * Complex.I)
        ((ℓ : ℂ) + (y2 : ℂ) * Complex.I)‖ₑ ≤ ENNReal.ofReal (Kb * heightMajorant τ y1 y2) := by
  intro a0 c A J e2 T σ ℓ mF rF ΛS α X M2f G P Q lam1 lam2 ω Pr Kb hT1
  let e12 : ℝ → ℝ := fun u => (1 + |u|) ^ (-12 : ℤ)
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hL : 16 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 16) hD
    simpa using h
  have hL0 : 0 < Real.log D := by linarith
  have hH0pos : (0 : ℝ) < 2 ^ jH := by positivity
  have hRpos : 0 < R := by rw [hRj]; positivity
  have hb0 : 0 < b := hb.pos
  have hv0 : 0 < v := hv.pos
  have ha00 : 0 < a0 := outsideSquarepartRadical_pos v b
  have hrad0 : 0 < natRadical b := natRadical_pos b
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hrad0
  have hcd : c * d = natRadical b := Nat.div_mul_cancel hd
  have hc0 : 0 < c := Nat.div_pos (Nat.le_of_dvd hrad0 hd) hd0
  have hcrad : c ∣ natRadical b := Dvd.intro d hcd
  have hcb : c ∣ b := hcrad.trans (natRadical_dvd b)
  have hcodd : Odd c := hb.of_dvd_nat hcb
  have hcsq : Squarefree c := (squarefree_natRadical b).squarefree_of_dvd hcrad
  have hA0 : 0 < A := Nat.mul_pos ha00 hd0
  have hvJ : v * J = A * b ^ 2 := Nat.mul_div_cancel' hvd
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, mul_zero] at hvJ
      have : 0 < A * b ^ 2 := by positivity
      omega
    · exact h
  have he10 : 0 < e1 := Nat.pos_of_dvd_of_pos he1 hJ0
  have hee : e1 * e2 = J := Nat.mul_div_cancel' he1
  have he20 : 0 < e2 := by
    rcases Nat.eq_zero_or_pos e2 with h | h
    · rw [h, mul_zero] at hee; omega
    · exact h
  have hP0 := Mollifier.poissonSeminorm_nonneg F
  have hM10 := numeratorSeminorm_nonneg H1
  have hM20 := numeratorSeminorm_nonneg H2
  have hσ : σ = -1 / 2 + eps := rfl
  have hℓ : ℓ = 1 / Real.log D := rfl
  have hα : α = fun t : ℕ => (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * 2 ^ jH) := rfl
  have hM2f : M2f = fun x => (starRingEnd ℂ) (H2 x) := rfl
  have hG : G = fun t s w1 w2 =>
      mellinTransform H1 w1 * mellinTransform M2f w2 * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) *
        shellMellinKernel F R (α t) sgn s * ((X : ℂ) ^ s) * ΛS t (1 + s + w1) (1 + s + w2) :=
    rfl
  have hΛS : ΛS = fun t z1 z2 => squarefreeLegContinuation g
      (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2)))
      (badPrimes g ∪ (v * b * rF t).primeFactors) z1 z2 := rfl
  have he12 : e12 = fun u => (1 + |u|) ^ (-12 : ℤ) := rfl
  have hKb : Kb = Pr * (CM * numeratorSeminorm H1 * Real.log D) *
      (CM * numeratorSeminorm H2 * Real.log D) * (CW * poissonSeminorm F * R ^ (-4 : ℤ)) *
      (Cres * eps ^ (-(71 : ℤ))) * (Cpair * eps ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ ω) :=
    rfl
  have hT0 : 0 ≤ T := by linarith
  intro τ y1 y2
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hs
  set w1 : ℂ := (ℓ : ℂ) + (y1 : ℂ) * Complex.I with hw1
  set w2 : ℂ := (ℓ : ℂ) + (y2 : ℂ) * Complex.I with hw2
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = τ := by simp [hs]
  have hw1re : w1.re = ℓ := by simp [hw1]
  have hw2re : w2.re = ℓ := by simp [hw2]
  have hz1re : (1 + s + w1).re = 1 + σ + ℓ := by simp [hs, hw1]
  have hz2re : (1 + s + w2).re = 1 + σ + ℓ := by simp [hs, hw2]
  have hz1im : (1 + s + w1).im = τ + y1 := by simp [hs, hw1]
  have hz2im : (1 + s + w2).im = τ + y2 := by simp [hs, hw2]
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hconv : ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖P * Q t‖ₑ * ‖G t s w1 w2‖ₑ =
      ENNReal.ofReal (∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖P * Q t‖ * ‖G t s w1 w2‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hconv]
  apply ENNReal.ofReal_le_ofReal
  have hfac : ∀ t, ‖P * Q t‖ * ‖G t s w1 w2‖ =
      ‖P * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * (X : ℂ) ^ s‖ * ‖mellinTransform H1 w1‖ *
        ‖mellinTransform M2f w2‖ * (‖Q t‖ * ‖shellMellinKernel F R (α t) sgn s‖ *
          ‖ΛS t (1 + s + w1) (1 + s + w2)‖) := by
    intro t
    simp only [hG, norm_mul]
    ring
  rw [Finset.sum_congr rfl (fun t _ => hfac t), ← Finset.mul_sum]
  -- The prefactor.
  have hPe : ‖P * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * (X : ℂ) ^ s‖ ≤ Pr :=
    norm_shiftedPrefactor_le hD hH0pos heps0 heps1 hv0 hb0 hA0 hJ0 hc0 he10 he20 hvJ hee hsre hw1re
      hw2re (w v) _ _
  -- The numerator transforms.
  have hM1 : ‖mellinTransform H1 w1‖ ≤ CM * numeratorSeminorm H1 * Real.log D * e12 y1 :=
    hM D N y1 H1 hD hN1 hND hH1 hH1s (bddAbove_numeratorSeminorm hH1 hH1s)
  obtain ⟨hM2c, hM2s⟩ := contDiff_conj_and_eq_zero hH2 hH2s
  have hM2 : ‖mellinTransform M2f w2‖ ≤ CM * numeratorSeminorm H2 * Real.log D * e12 y2 := by
    have h := hM D N y2 M2f hD hN1 hND hM2c hM2s (bddAbove_numeratorSeminorm hM2c hM2s)
    rwa [hM2f, numeratorSeminorm_conj] at h
  -- (iii)-(v) the frequency sum
  have hWb : ∀ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖shellMellinKernel F R (α t) sgn s‖ ≤
      CW * poissonSeminorm F * R ^ (-4 : ℤ) * e12 τ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hαt : 0 < α t := by
      have : (0 : ℝ) < t := by exact_mod_cast ht1
      rw [hα]; positivity
    have h := hW F R (α t) sgn s hF hFc ⟨jR, hRj⟩ hαt (hsgn.symm.imp id id |>.elim
      (fun h => Or.inl h) (fun h => Or.inr h)) (by rw [hsre, hσ]; linarith)
      (by rw [hsre, hσ]; linarith)
    rwa [hsim] at h
  have hQb : ∀ t, ‖Q t‖ ≤ |((squarefreeRamanujanFactor c t : ℤ) : ℝ)| := fun t =>
    norm_sign_char_le t (mF t) (A : ℤ) (squarefreeRamanujanFactor c t)
  have hz1a : 1 / 2 + eps ≤ (1 + s + w1).re := by rw [hz1re, hσ]; linarith
  have hz2a : 1 / 2 + eps ≤ (1 + s + w2).re := by rw [hz2re, hσ]; linarith
  have hΛb : ∀ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖ΛS t (1 + s + w1) (1 + s + w2)‖ ≤
      ‖twistL g (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) (1 + s + w1) *
        twistL g (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) (1 + s + w2)‖ *
        (Cres * eps ^ (-(71 : ℤ)) * (8 : ℝ) ^ (v * b * rF t).primeFactors.card) := by
    intro t ht
    obtain ⟨hr1, hfund⟩ :=
      one_le_squareRootOfSquarePart_and_isFundamental hsgn hc0 (Finset.mem_Icc.mp ht).1
    have h := hres v b (rF t) (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) eps
      (1 + s + w1) (1 + s + w2) hv hb hr1 hfund heps0 heps1 hz1a hz2a
    rw [hΛS]
    simp only [squarefreeLegContinuation, norm_mul]
    rw [← norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hpairb := hpair v b c T sgn eps (1 + s + w1) (1 + s + w2) hv hb hcodd hcsq hcb hT1 hsgn
    heps0 (by linarith) (by rw [hz1re, hσ]; linarith) (by rw [hz1re, hσ]; linarith)
    (by rw [hz2re, hσ]; linarith) (by rw [hz2re, hσ]; linarith)
  rw [hz1im, hz2im] at hpairb
  have hsum : ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖Q t‖ * ‖shellMellinKernel F R (α t) sgn s‖ *
      ‖ΛS t (1 + s + w1) (1 + s + w2)‖ ≤
        (CW * poissonSeminorm F * R ^ (-4 : ℤ) * e12 τ) * (Cres * eps ^ (-(71 : ℤ))) *
          (Cpair * eps ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ ω *
            ((1 + |τ + y1|) ^ 2 * (1 + |τ + y2|) ^ 2)) :=
    sum_mul_mul_le_of_le (Finset.Icc 1 ⌊T⌋₊) (fun t => ‖Q t‖)
      (fun t => ‖shellMellinKernel F R (α t) sgn s‖)
      (fun t => ‖ΛS t (1 + s + w1) (1 + s + w2)‖)
      (fun t => |((squarefreeRamanujanFactor c t : ℤ) : ℝ)|)
      (fun t => (8 : ℝ) ^ (v * b * rF t).primeFactors.card)
      (fun t => ‖twistL g (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) (1 + s + w1) *
        twistL g (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) (1 + s + w2)‖)
      (by rw [he12]; positivity) (by positivity) hQb hWb hΛb
      (fun t => norm_nonneg _) (fun t => norm_nonneg _) (fun t => norm_nonneg _) hpairb
  have hM10' : 0 ≤ ‖mellinTransform H1 w1‖ := norm_nonneg _
  have hM20' : 0 ≤ ‖mellinTransform M2f w2‖ := norm_nonneg _
  have hsum0 : 0 ≤ ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖Q t‖ * ‖shellMellinKernel F R (α t) sgn s‖ *
      ‖ΛS t (1 + s + w1) (1 + s + w2)‖ := Finset.sum_nonneg fun _ _ => by positivity
  calc _ ≤ Pr * (CM * numeratorSeminorm H1 * Real.log D * e12 y1) *
        (CM * numeratorSeminorm H2 * Real.log D * e12 y2) *
        ((CW * poissonSeminorm F * R ^ (-4 : ℤ) * e12 τ) * (Cres * eps ^ (-(71 : ℤ))) *
          (Cpair * eps ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ ω *
            ((1 + |τ + y1|) ^ 2 * (1 + |τ + y2|) ^ 2))) := by
        gcongr
    _ = Kb * heightMajorant τ y1 y2 := by
        rw [hKb, heightMajorant, he12]
        ring

/-- The scalar identity closing the block bound. -/
private lemma outerBlock_constant_identity
    {π3 CM M1 M2 L CW P R R4 R3 Cres e71 e2 e73 Cpair c T w72 D Hσ Hs H W l1 l2 sv sA b hc : ℝ}
    (hc0 : c ≠ 0) (hD0 : D ≠ 0) (hR : R ≠ 0) (hH : H ≠ 0) (hb : b ≠ 0)
    (hsA : sA ≠ 0) (hT : T = 8 * R * c * H / (b ^ 2 * D)) (hHσ : Hσ = Hs / H)
    (hR4 : R4 = R3 / R) (he : e73 = e71 * e2) :
    π3 * ((D * Hσ * W * l1 * l2 * sv / (2 * c * sA)) * (CM * M1 * L) * (CM * M2 * L) *
      (CW * P * R4) * (Cres * e71) * (Cpair * e2 * c * T * w72) * hc) =
      π3 * (CM ^ 2 * CW * Cres * Cpair * 4 * hc) * e73 * P * M1 * M2 * L ^ 2 * R3 * Hs *
        (W * sv) * (l1 * l2) * (c * w72 / (b ^ 2 * sA)) := by
  subst hT hHσ hR4 he
  have key : D * (Hs / H) / (2 * c * sA) * (R3 / R) * (c * (8 * R * c * H / (b ^ 2 * D))) =
      4 * (Hs * R3) * (c / (b ^ 2 * sA)) := by
    field_simp
    ring
  calc _ = π3 * (CM ^ 2 * CW * Cres * Cpair * hc) * (e71 * e2) * P * M1 * M2 * L ^ 2 *
        (W * sv) * (l1 * l2) * w72 *
        (D * (Hs / H) / (2 * c * sA) * (R3 / R) * (c * (8 * R * c * H / (b ^ 2 * D)))) := by
        ring
    _ = _ := by rw [key]; ring

/-- The bound for the `t`-sum of one outer block of the shifted transfer Mellin expression. -/
private lemma exists_norm_outerBlock_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D N H0 R eps : ℝ), Real.exp 16 ≤ D → 1 ≤ N → N ≤ D ^ 2 →
      (∃ j : ℕ, H0 = 2 ^ j) → (∃ j : ℕ, R = 2 ^ j) → 0 < eps → eps ≤ 1 / 32 →
      eps + 1 / Real.log D ≤ 1 / 8 →
      ∀ (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) H1 → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H1 x = 0) →
        ContDiff ℝ (⊤ : ℕ∞) H2 → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0) →
        ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      ∀ (v b d e1 : ℕ) (sgn : ℤ), Odd v → Odd b → d ∣ natRadical b →
        v ∣ outsideSquarepartRadical v b * d * b ^ 2 →
        e1 ∣ outsideSquarepartRadical v b * d * b ^ 2 / v → (sgn = 1 ∨ sgn = -1) →
        ‖∑ t ∈ Finset.Icc 1
            ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊,
            transferMellinTerm g D H0 R (-1 / 2 + eps) w H1 H2 F v b d e1 sgn t‖ ≤
          K * eps ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H1 *
            numeratorSeminorm H2 * (Real.log D) ^ 2 * R ^ (-(3 : ℤ)) *
            H0 ^ ((1 : ℝ) / 2 + eps) * (‖w v‖ * Real.sqrt (v : ℝ)) *
            (|normalizedHeckeCoeff g e1| *
              |normalizedHeckeCoeff g (outsideSquarepartRadical v b * d * b ^ 2 / v / e1)|) *
            (((natRadical b / d : ℕ) : ℝ) * (72 : ℝ) ^ (v * b).primeFactors.card /
              ((b : ℝ) ^ 2 * Real.sqrt ((outsideSquarepartRadical v b * d : ℕ) : ℝ))) := by
  obtain ⟨CM, hCM0, hM⟩ := mellinTransform_numerator_decay
  obtain ⟨CW, hCW0, hW⟩ := shellMellinKernel_decay (-1 / 2) 0
  obtain ⟨Cres, hCres0, hres⟩ := squarefreeLegResidual_norm_le hRP g
  obtain ⟨Cpair, hCpair0, hpair⟩ := frequencyPairSum_le hRP g
  set K : ℝ := (1 / (2 * Real.pi)) ^ 3 * (CM ^ 2 * CW * Cres * Cpair * 4 * heightConst) with hK
  have hK0 : 0 ≤ K := by
    have := heightConst_nonneg
    rw [hK]; positivity
  refine ⟨K, hK0, ?_⟩
  intro D N H0 R eps hD hN1 hND hH0 hR heps0 heps1 heps2 w H1 H2 F hH1 hH1s hH2 hH2s hF hFc
    v b d e1 sgn hv hb hd hvd he1 hsgn
  -- basic positivity
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hL : 16 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 16) hD
    simpa using h
  have hL0 : 0 < Real.log D := by linarith
  obtain ⟨jH, rfl⟩ := hH0
  obtain ⟨jR, hRj⟩ := hR
  have hH0pos : (0 : ℝ) < 2 ^ jH := by positivity
  have hRpos : 0 < R := by rw [hRj]; positivity
  have hb0 : 0 < b := hb.pos
  have hv0 : 0 < v := hv.pos
  set a0 := outsideSquarepartRadical v b with ha0
  have ha00 : 0 < a0 := outsideSquarepartRadical_pos v b
  have hrad0 : 0 < natRadical b := natRadical_pos b
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hrad0
  set c := natRadical b / d with hcdef
  have hcd : c * d = natRadical b := Nat.div_mul_cancel hd
  have hc0 : 0 < c := Nat.div_pos (Nat.le_of_dvd hrad0 hd) hd0
  have hcrad : c ∣ natRadical b := Dvd.intro d hcd
  have hcb : c ∣ b := hcrad.trans (natRadical_dvd b)
  have hcodd : Odd c := hb.of_dvd_nat hcb
  have hcsq : Squarefree c := (squarefree_natRadical b).squarefree_of_dvd hcrad
  set A := a0 * d with hAdef
  have hA0 : 0 < A := Nat.mul_pos ha00 hd0
  set J := A * b ^ 2 / v with hJdef
  have hvJ : v * J = A * b ^ 2 := Nat.mul_div_cancel' hvd
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, mul_zero] at hvJ
      have : 0 < A * b ^ 2 := by positivity
      omega
    · exact h
  set e2 := J / e1 with he2def
  have he10 : 0 < e1 := Nat.pos_of_dvd_of_pos he1 hJ0
  have hee : e1 * e2 = J := Nat.mul_div_cancel' he1
  have he20 : 0 < e2 := by
    rcases Nat.eq_zero_or_pos e2 with h | h
    · rw [h, mul_zero] at hee; omega
    · exact h
  set T : ℝ := 8 * R * (c : ℝ) * 2 ^ jH / ((b : ℝ) ^ 2 * D) with hTdef
  set σ : ℝ := -1 / 2 + eps with hσ
  set ℓ : ℝ := 1 / Real.log D with hℓ
  -- the right-hand side is nonnegative
  set Rhs : ℝ := K * eps ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H1 *
      numeratorSeminorm H2 * (Real.log D) ^ 2 * R ^ (-(3 : ℤ)) *
      (2 ^ jH : ℝ) ^ ((1 : ℝ) / 2 + eps) * (‖w v‖ * Real.sqrt (v : ℝ)) *
      (|normalizedHeckeCoeff g e1| * |normalizedHeckeCoeff g e2|) *
      ((c : ℝ) * (72 : ℝ) ^ (v * b).primeFactors.card /
        ((b : ℝ) ^ 2 * Real.sqrt (A : ℝ))) with hRhs
  have hP0 := Mollifier.poissonSeminorm_nonneg F
  have hM10 := numeratorSeminorm_nonneg H1
  have hM20 := numeratorSeminorm_nonneg H2
  have hRhs0 : 0 ≤ Rhs := by rw [hRhs]; positivity
  change _ ≤ Rhs
  -- empty case
  by_cases hT1 : T < 1
  · have hfl : ⌊T⌋₊ = 0 := Nat.floor_eq_zero.mpr hT1
    rw [hfl]
    simpa using hRhs0
  rw [not_lt] at hT1
  -- the shape of a term
  set mF : ℕ → ℤ := fun t => sgn * (c : ℤ) * (t : ℤ) with hmF
  set rF : ℕ → ℕ := fun t => squareRootOfSquarePart (mF t) with hrF
  set ΛS : ℕ → ℂ → ℂ → ℂ := fun t z1 z2 => squarefreeLegContinuation g
    (frequencyDiscriminant (mF t / ((rF t : ℤ) ^ 2))) (badPrimes g ∪ (v * b * rF t).primeFactors)
    z1 z2 with hΛS
  set α : ℕ → ℝ := fun t => (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * 2 ^ jH) with hα
  set X : ℝ := 2 ^ jH / ((A : ℝ) * (b : ℝ) ^ 2) with hX
  set M2f : ℝ → ℂ := fun x => (starRingEnd ℂ) (H2 x) with hM2f
  set G : ℕ → ℂ → ℂ → ℂ → ℂ := fun t s w1 w2 =>
    mellinTransform H1 w1 * mellinTransform M2f w2 * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) *
      shellMellinKernel F R (α t) sgn s * ((X : ℂ) ^ s) * ΛS t (1 + s + w1) (1 + s + w2)
    with hG
  set P : ℂ := ((D : ℂ) * w v * (normalizedHeckeCoeff g e1 : ℝ) *
      (normalizedHeckeCoeff g e2 : ℝ)) / (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ)) with hP
  set Q : ℕ → ℂ := fun t => (-1 : ℂ) ^ t * quadraticCharacter (mF t) (A : ℤ) *
      (squarefreeRamanujanFactor c t : ℂ) with hQ
  have hterm : ∀ t, transferMellinTerm g D (2 ^ jH) R σ w H1 H2 F v b d e1 sgn t =
      (P * Q t) * verticalIntegral σ (fun s => verticalIntegral ℓ (fun w1 =>
        verticalIntegral ℓ (fun w2 => G t s w1 w2))) := fun t => rfl
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  have hmain := enorm_sum_mul_tripleVerticalIntegral_le σ ℓ (Finset.Icc 1 ⌊T⌋₊) (fun t => P * Q t) G
  -- the constants of the pointwise bound
  set e12 : ℝ → ℝ := fun u => (1 + |u|) ^ (-12 : ℤ) with he12
  set lam1 : ℝ := |normalizedHeckeCoeff g e1| with hlam1
  set lam2 : ℝ := |normalizedHeckeCoeff g e2| with hlam2
  set ω : ℕ := (v * b).primeFactors.card with hω
  set Pr : ℝ := D * (2 ^ jH : ℝ) ^ σ * ‖w v‖ * lam1 * lam2 * Real.sqrt (v : ℝ) /
      (2 * (c : ℝ) * Real.sqrt (A : ℝ)) with hPr
  set Kb : ℝ := Pr * (CM * numeratorSeminorm H1 * Real.log D) *
      (CM * numeratorSeminorm H2 * Real.log D) * (CW * poissonSeminorm F * R ^ (-4 : ℤ)) *
      (Cres * eps ^ (-(71 : ℤ))) * (Cpair * eps ^ (-(2 : ℤ)) * (c : ℝ) * T * (72 : ℝ) ^ ω)
    with hKb
  have hT0 : 0 ≤ T := by linarith
  have hPr0 : 0 ≤ Pr := by rw [hPr]; positivity
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  -- pointwise bound
  have hpt : ∀ τ y1 y2 : ℝ, ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, ‖P * Q t‖ₑ *
      ‖G t ((σ : ℂ) + (τ : ℂ) * Complex.I) ((ℓ : ℂ) + (y1 : ℂ) * Complex.I)
        ((ℓ : ℂ) + (y2 : ℂ) * Complex.I)‖ₑ ≤ ENNReal.ofReal (Kb * heightMajorant τ y1 y2) :=
    norm_outerBlockIntegrand_le g hCM0 hCW0 hCres0 hM hW hres hpair D N jH R eps hD hN1 hND jR hRj
      heps0 heps1 heps2 w H1 H2 F hH1 hH1s hH2 hH2s hF hFc v b d e1 sgn hv hb hd hvd he1 hsgn hT1
  have hint := lintegral_heightMajorant_le Kb hKb0
  have htot := hmain.trans (mul_le_mul' le_rfl ((lintegral_mono fun τ => lintegral_mono
    fun y1 => lintegral_mono fun y2 => hpt τ y1 y2).trans hint))
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := div_nonneg zero_le_one (by positivity)
  have hpi3 : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 3 := pow_nonneg hpi0 3
  rw [← ENNReal.ofReal_pow hpi0, ← ENNReal.ofReal_mul hpi3,
    ← ofReal_norm] at htot
  refine ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hpi3 (mul_nonneg hKb0 heightConst_nonneg))).mp htot).trans (le_of_eq ?_)
  -- the final scalar identity
  have hRne : R ≠ 0 := hRpos.ne'
  have hH0ne : (2 ^ jH : ℝ) ≠ 0 := hH0pos.ne'
  have hR4 : R ^ (-4 : ℤ) = R ^ (-(3 : ℤ)) / R := by
    rw [show (-4 : ℤ) = -(3 : ℤ) - 1 by norm_num, zpow_sub₀ hRne, zpow_one]
  have heps71 : eps ^ (-(71 : ℤ)) * eps ^ (-(2 : ℤ)) = eps ^ (-(73 : ℤ)) := by
    rw [← zpow_add₀ heps0.ne']; norm_num
  have hHσ : (2 ^ jH : ℝ) ^ σ = (2 ^ jH : ℝ) ^ ((1 : ℝ) / 2 + eps) / 2 ^ jH := by
    rw [hσ, show (-1 / 2 + eps : ℝ) = ((1 : ℝ) / 2 + eps) - 1 by ring,
      Real.rpow_sub_one hH0ne]
  have hcne : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
  have hAne : Real.sqrt (A : ℝ) ≠ 0 := by
    have : (0 : ℝ) < A := by exact_mod_cast hA0
    exact (Real.sqrt_pos.mpr this).ne'
  have hDne : D ≠ 0 := hDpos.ne'
  rw [hKb, hPr, hRhs, hK]
  exact outerBlock_constant_identity hcne hDne hRne hH0ne hbne hAne hTdef hHσ hR4 heps71.symm

/-- Let `D ≥ e^16`, `L = log D`, `1 ≤ U, N ≤ D²`, `U N ≤ D`, `0 < ε ≤ 1/32` and
`ε + 1/L ≤ 1/8`. Let `w` be a finitely supported coefficient function supported on positive
`v ≤ U²` coprime to `P_g`, let `H₁, H₂` be smooth functions supported in `[1/2, 2N]` and let
`F ∈ C_c^∞(ℝ)`. For `H₀, R ∈ {2^j : j ≥ 0}`,
`|ℬ_{H₀,R}(D; w,H₁,H₂,F)| ≤ C_g ε^{-73} 𝒜(F) 𝓜₁₂(H₁) 𝓜₁₂(H₂) L² R^{-3} H₀^{1/2+ε}
  ∑_{v ≤ U²} |w_v| v^{1/2} 𝔅_{H₀}(v)`,
with a constant `C_g` depending only on `g`. -/
theorem norm_transferNonzeroBlock_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D U N eps : ℝ), Real.exp 16 ≤ D → 1 ≤ U → U ≤ D ^ 2 → 1 ≤ N → N ≤ D ^ 2 →
        U * N ≤ D → 0 < eps → eps ≤ 1 / 32 → eps + 1 / Real.log D ≤ 1 / 8 →
        ∀ (w : ℕ →₀ ℂ),
          (∀ v ∈ w.support, 0 < v ∧ (v : ℝ) ≤ U ^ 2 ∧ Nat.Coprime v (badProduct g)) →
        ∀ (H1 H2 F : ℝ → ℂ),
          ContDiff ℝ (⊤ : ℕ∞) H1 → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H1 x = 0) →
          ContDiff ℝ (⊤ : ℕ∞) H2 → (∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0) →
          ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
        ∀ (H0 R : ℝ), (∃ j : ℕ, H0 = 2 ^ j) → (∃ j : ℕ, R = 2 ^ j) →
          ‖transferNonzeroBlock g D U N H0 R w H1 H2 F‖ ≤
            C * eps ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H1 *
              numeratorSeminorm H2 * (Real.log D) ^ 2 * R ^ (-(3 : ℤ)) *
              H0 ^ ((1 : ℝ) / 2 + eps) *
              ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊, ‖w v‖ * Real.sqrt (v : ℝ) * squarepartMass H0 v := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_norm_outerBlock_le hRP g
  refine ⟨2 * K + 1, by positivity, ?_⟩
  intro D U N eps hD hU1 hUD hN1 hND hUN heps0 heps1 heps2 w hw H1 H2 F hH1 hH1s hH2 hH2s hF hFc
    H0 R hH0 hR
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hD1 : 1 < D :=
    lt_of_lt_of_le (by have := Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0); linarith) hD
  have hsupp1 : Function.support H1 ⊆ Set.Icc (1 / 2) (2 * N) := fun x hx => by
    by_contra h; exact hx (hH1s x h)
  have hsupp2 : Function.support H2 ⊆ Set.Icc (1 / 2) (2 * N) := fun x hx => by
    by_contra h; exact hx (hH2s x h)
  rw [transferNonzeroBlock_eq_transferMellinExpression hRP g D U N H0 R w H1 H2 F hD hU1 hN1
    hH0 hR hw hH1 hsupp1 hH2 hsupp2 hF hFc,
    transferMellinExpression_one_eq_shift hRP g hD hU1 hN1 hND hH0 hR heps0 heps1 w H1 H2 F hH1
      hH1s hH2 hH2s hF hFc]
  obtain ⟨jH, hjH⟩ := hH0
  have hH0pos : 0 < H0 := by rw [hjH]; positivity
  have hRpos : 0 < R := by obtain ⟨j, hj⟩ := hR; rw [hj]; positivity
  unfold transferMellinExpression
  rw [ite_eq_left ⟨hD1, by linarith, by linarith, hH0pos, hRpos⟩]
  set Z : ℝ := eps ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H1 *
    numeratorSeminorm H2 * (Real.log D) ^ 2 * R ^ (-(3 : ℤ)) * H0 ^ ((1 : ℝ) / 2 + eps) with hZ
  have hZ0 : 0 ≤ Z := by
    have := Mollifier.poissonSeminorm_nonneg F
    have := numeratorSeminorm_nonneg H1
    have := numeratorSeminorm_nonneg H2
    rw [hZ]; positivity
  have hmass0 : ∀ v, 0 ≤ squarepartMass H0 v := by
    intro v
    unfold squarepartMass
    exact Finset.sum_nonneg fun x _ => by positivity
  -- the bound for each `v`
  have hvb : ∀ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun v => Nat.Coprime v (badProduct g)),
      ‖∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
            ∑ sgn ∈ ({1, -1} : Finset ℤ),
              ∑ t ∈ Finset.Icc 1
                  ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊,
                transferMellinTerm g D H0 R (-1 / 2 + eps) w H1 H2 F v b d e1 sgn t‖ ≤
        2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * squarepartMass H0 v := by
    intro v hv
    obtain ⟨_, hvcop⟩ := Finset.mem_filter.mp hv
    have hvodd : Odd v := odd_of_coprime_badProduct hvcop
    set mt : ℕ → ℕ → ℝ := fun b d => ((natRadical b / d : ℕ) : ℝ) *
      (divisorFunction 4 (outsideSquarepartRadical v b * d * b ^ 2 / v) : ℝ) *
      (72 : ℝ) ^ (v * b).primeFactors.card /
      ((b : ℝ) ^ 2 * Real.sqrt ((outsideSquarepartRadical v b * d : ℕ) : ℝ)) with hmt
    have hblock : ∀ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∀ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
        ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
          ∑ sgn ∈ ({1, -1} : Finset ℤ),
            ‖∑ t ∈ Finset.Icc 1
                ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊,
              transferMellinTerm g D H0 R (-1 / 2 + eps) w H1 H2 F v b d e1 sgn t‖ ≤
          2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * mt b d := by
      intro b hb d hd
      obtain ⟨_, _, hbcop, _⟩ := Finset.mem_filter.mp hb
      have hbodd : Odd b := odd_of_coprime_badProduct hbcop
      obtain ⟨hdrad, hvd⟩ := Finset.mem_filter.mp hd
      have hdrad' : d ∣ natRadical b := Nat.dvd_of_mem_divisors hdrad
      set J := outsideSquarepartRadical v b * d * b ^ 2 / v with hJ
      have hJ1 : 1 ≤ J := by
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdrad' (natRadical_pos b)
        have hpos : 0 < outsideSquarepartRadical v b * d * b ^ 2 :=
          Nat.mul_pos (Nat.mul_pos (outsideSquarepartRadical_pos v b) hd0)
            (pow_pos hbodd.pos 2)
        exact Nat.div_pos (Nat.le_of_dvd hpos hvd) hvodd.pos
      set Y : ℝ := ((natRadical b / d : ℕ) : ℝ) * (72 : ℝ) ^ (v * b).primeFactors.card /
        ((b : ℝ) ^ 2 * Real.sqrt ((outsideSquarepartRadical v b * d : ℕ) : ℝ)) with hY
      have hY0 : 0 ≤ Y := by rw [hY]; positivity
      calc _ ≤ ∑ e1 ∈ J.divisors, ∑ sgn ∈ ({1, -1} : Finset ℤ),
            K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) *
              (|normalizedHeckeCoeff g e1| * |normalizedHeckeCoeff g (J / e1)|) * Y := by
            apply Finset.sum_le_sum
            intro e1 he1
            apply Finset.sum_le_sum
            intro sgn hsgn
            have hsgn' : sgn = 1 ∨ sgn = -1 := by simpa using hsgn
            have h := hK D N H0 R eps hD hN1 hND ⟨jH, hjH⟩ hR heps0 heps1 heps2 w H1 H2 F hH1
              hH1s hH2 hH2s hF hFc v b d e1 sgn hvodd hbodd hdrad' hvd
              (Nat.dvd_of_mem_divisors he1) hsgn'
            calc _ ≤ _ := h
              _ = _ := by rw [hZ, hY]; ring
        _ = 2 * (K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * Y) *
            ∑ x ∈ J.divisorsAntidiagonal,
              |normalizedHeckeCoeff g x.1| * |normalizedHeckeCoeff g x.2| := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
              |normalizedHeckeCoeff g a| * |normalizedHeckeCoeff g b|), Finset.mul_sum]
            refine Finset.sum_congr rfl fun e1 _ => ?_
            rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
            ring
        _ ≤ 2 * (K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * Y) * (divisorFunction 4 J : ℝ) := by
            apply mul_le_mul_of_nonneg_left
                (sum_abs_normalizedHeckeCoeff_mul_le_divisorFunction hRP g J)
            positivity
        _ = 2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * mt b d := by
            rw [hmt, hY, hJ]
            ring
    have hmt0 : ∀ b d, 0 ≤ mt b d := fun b d => by rw [hmt]; positivity
    have hW0 : 0 ≤ 2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) := by positivity
    -- the index set of the Mellin expression sits inside the square-part index
    have hmass : ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2), mt b d ≤
          squarepartMass H0 v := by
      unfold squarepartMass squarepartIndex
      rw [Finset.sum_image (fun x _ y _ h => by
        obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl), Finset.sum_sigma]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨hbI, hb2, hbcop, hbp⟩ := Finset.mem_filter.mp hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, ?_⟩,
          odd_of_coprime_badProduct hbcop,
              fun p hp hpb => hbp p (Nat.prime_of_mem_primeFactors hp) hpb⟩
        apply Nat.le_floor
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact hb2
      · intro b _ _
        exact Finset.sum_nonneg fun d _ => hmt0 b d
    calc _ ≤ ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
            ∑ sgn ∈ ({1, -1} : Finset ℤ),
              ‖∑ t ∈ Finset.Icc 1
                  ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊,
                transferMellinTerm g D H0 R (-1 / 2 + eps) w H1 H2 F v b d e1 sgn t‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e1 _ => ?_)
          exact norm_sum_le _ _
      _ ≤ ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * mt b d :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => hblock b hb d hd
      _ = 2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter
          (fun b : ℕ => ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2), mt b d := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hW0
  calc _ ≤ ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun v => Nat.Coprime v (badProduct g)),
        2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * squarepartMass H0 v :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hvb)
    _ ≤ ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        2 * K * Z * (‖w v‖ * Real.sqrt (v : ℝ)) * squarepartMass H0 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => by have := hmass0 v; positivity)
    _ = 2 * K * Z * ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        ‖w v‖ * Real.sqrt (v : ℝ) * squarepartMass H0 v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ (2 * K + 1) * Z * ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        ‖w v‖ * Real.sqrt (v : ℝ) * squarepartMass H0 v := by
        have hs0 : 0 ≤ ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
            ‖w v‖ * Real.sqrt (v : ℝ) * squarepartMass H0 v :=
          Finset.sum_nonneg fun v _ => by have := hmass0 v; positivity
        have : 2 * K * Z ≤ (2 * K + 1) * Z := by nlinarith
        exact mul_le_mul_of_nonneg_right this hs0
    _ = _ := by rw [hZ]; ring


end AnalyticRankExpDecay

end
