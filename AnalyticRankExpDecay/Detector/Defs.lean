module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Definitions for the detector

The notation of the detector steps. For a newform `f` and a discriminant
`Δ`, the conductor scale `𝒞_f(D, y) = √q_f D y / 2π`, its logarithm and the native twist scale
`C_Δ`; the smooth cutoffs `ρ_cut`, `η_cut`, `ψ_num` and the transfer lift `𝒯_Y`; the Gamma measure
`μ_κ` and the heat sum `B_Δ(v)`; the positive derivative integrals, short monomials and monomial
profiles; the derivative generating function `E_{j,d}(u) = exp(j ℬ_ker(u) + d 𝒞_ker(u))` with its
Taylor coefficients and the detector polynomials `P_{ρ,j,c}`; and the Gamma detector, the band
kernel and the polynomial profiles and sums built from them.

## Main definitions

* `halfWeight`, `conductorScale`, `logConductor`, `nativeTwistScale`, `nativeTwistLog`: scales.
* `nativeAveragingFamily`: the discriminants `Δ ∈ 𝒞_{f,s₀,r₀}` with `a₀ D ≤ |Δ| ≤ a₁ D`.
* `detectorCutoff`, `numeratorCutoff`, `shortCutoff`, `averagingCutoff`: the cutoffs.
* `transferLift`: `(𝒯_Y W)(y, n) = ω(y) χ_low(n) W(y, n) ψ_num(n / Y)`.
* `gammaMeasure`, `gammaNormalizer`, `heatSum`: `μ_κ`, `Γ(κ_f + δ)/Γ(κ_f)` and `B_Δ(v)`.
* `positiveDerivativeIntegral`, `shortMonomial`, `monomialProfile`: `𝒟_{Δ,m}`, `R_{v,m}(Δ)` and
  `W_{v,m}(c, n)`.
* `monomialTransferProfile`, `monomialBandTransferProfile`: the transferred monomial profiles.
* `derivativeGenerator`, `detectorTaylorCoeff`, `detectorTaylorPolynomial`,
  `detectorMonomialCoeff`: `E_{j,d}`, `q_h(j, d)`, `Q_{ρ,j,d}` and `b_a(j, d)`.
* `parameterDetectorPolynomial`, `detectorPolynomial`: `P^♯_{ρ,j,d}(s) = s^j Q_{ρ,j,d}(s² - 1)` and
  `P_{ρ,j,c}`.
* `preGammaDetector`, `gammaDetector`, `detectorError`: `F₀`, `F_Γ` and `h_err`.
* `polynomialProfile`, `polynomialDerivative`, `polynomialShort`, `polynomialSmooth`,
  `polynomialFinite`: the polynomial analogues of the monomial objects.
* `bandKernel`: the band kernel `k_c(x)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Scales, the native averaging family and the detector cutoffs -/

/-- `κ_f = k_f / 2`. -/
noncomputable def halfWeight (f : HolomorphicNewform) : ℝ := (weight f : ℝ) / 2

/-- `J₀(f) = 2^40 + 2 k_f`. -/
def initialDerivativeOrder (f : HolomorphicNewform) : ℕ := 2 ^ 40 + 2 * weight f

/-- `𝒞_f(D, y) = √q_f · D · y / (2π)`. -/
noncomputable def conductorScale (f : HolomorphicNewform) (D y : ℝ) : ℝ :=
  Real.sqrt (level f : ℝ) * D * y / (2 * Real.pi)

open scoped Classical in
/-- `𝒜_{f,s₀,r₀}(D) = {Δ ∈ 𝒞_{f,s₀,r₀} : a₀ D ≤ |Δ| ≤ a₁ D}`, encoded as the integer interval
from `-⌈a₁ D⌉` to `⌈a₁ D⌉`, filtered by the displayed predicates. -/
noncomputable def nativeAveragingFamily (f : HolomorphicNewform) (sign residue : ℤ)
    (D a₀ a₁ : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈a₁ * D⌉) ⌈a₁ * D⌉).filter fun Δ =>
    Δ ∈ localClass f sign residue ∧ a₀ * D ≤ |(Δ : ℝ)| ∧ |(Δ : ℝ)| ≤ a₁ * D

/-- `ρ_cut(t) = smoothTransition(t)`. -/
noncomputable def detectorCutoff : ℝ → ℝ := Real.smoothTransition

/-- `ψ_num(t) = 1 - smoothTransition(t - 1)`. -/
noncomputable def numeratorCutoff (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

/-! ### Twist scales and the averaging cutoff -/

/-- `C_Δ = 𝒞_f(1, |Δ|)`. -/
noncomputable def nativeTwistScale (f : HolomorphicNewform) (Δ : ℤ) : ℝ :=
  conductorScale f 1 |(Δ : ℝ)|

/-- `c_f(D, y) = log 𝒞_f(D, y)`. -/
noncomputable def logConductor (f : HolomorphicNewform) (D y : ℝ) : ℝ :=
  Real.log (conductorScale f D y)

/-- `C_+^ext = sup {𝒞_f(D, y) : y ∈ [a_e, a_f]}`, where `I^ext = [a_e, a_f]`. -/
noncomputable def extendedScale (f : HolomorphicNewform) (D ae af : ℝ) : ℝ :=
  sSup ((fun y => conductorScale f D y) '' Set.Icc ae af)

/-- `η_cut(t) = 1 - ρ_cut(2|t| - 1)`. -/
noncomputable def shortCutoff (t : ℝ) : ℝ := 1 - detectorCutoff (2 * |t| - 1)

/-- `χ_low(n) = ρ_cut(2n - 1)`. -/
noncomputable def lowerCoefficientCutoff (n : ℝ) : ℝ := detectorCutoff (2 * n - 1)

/-- `ω(y) = ρ_cut((y - a_e)/(a_0 - a_e)) · ρ_cut((a_f - y)/(a_f - a_1))`, for
`0 < a_e < a_0 < a_1 < a_f` and `I^ext = [a_e, a_f]`. -/
noncomputable def averagingCutoff (ae a₀ a₁ af y : ℝ) : ℝ :=
  detectorCutoff ((y - ae) / (a₀ - ae)) * detectorCutoff ((af - y) / (af - a₁))

/-! ### The transfer lift, the Gamma measure and the heat sum -/

/-- `c_Δ = log C_Δ`. -/
noncomputable def nativeTwistLog (f : HolomorphicNewform) (Δ : ℤ) : ℝ :=
  Real.log (nativeTwistScale f Δ)

/-- `c_- = c_f(D, a₀)`. -/
noncomputable def lowerLogScale (f : HolomorphicNewform) (D a₀ : ℝ) : ℝ :=
  logConductor f D a₀

open scoped Classical in
/-- The transfer lift `(𝒯_Y W)(y, n) = ω(y) χ_low(n) W(y, n) ψ_num(n / Y)` when
`a_e < y < a_f` and `n > 1/2`, and `0` otherwise. -/
noncomputable def transferLift (ae a₀ a₁ af Y : ℝ) (W : ℝ → ℝ → ℂ) (y n : ℝ) : ℂ :=
  if ae < y ∧ y < af ∧ 1 / 2 < n then
    (averagingCutoff ae a₀ a₁ af y : ℂ) * (lowerCoefficientCutoff n : ℂ) * W y n *
      (numeratorCutoff (n / Y) : ℂ)
  else 0

/-- `μ_κ`: the measure on `ℝ` with density `x ^ (κ-1) e^{-x} / Γ(κ)` on `x > 0` and `0`
elsewhere, with respect to Lebesgue measure. -/
noncomputable def gammaMeasure (κ : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x => ENNReal.ofReal
      (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0))

/-- `G_f(D, j) = Γ(κ_f + δ) / Γ(κ_f)` where `δ = j / L`. -/
noncomputable def gammaNormalizer (f : HolomorphicNewform) (D : ℝ) (j : ℕ) : ℝ :=
  Real.Gamma (halfWeight f + modelShift D j) / Real.Gamma (halfWeight f)

/-- `B_Δ(v) = ∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} (n v / C_Δ)^{κ_f} e^{-n v / C_Δ} / Γ(κ_f)`. -/
noncomputable def heatSum (f : HolomorphicNewform) (Δ : ℤ) (v : ℝ) : ℂ :=
  ∑' n : ℕ,
    ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
      (((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ) ^ halfWeight f *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ)) /
        Real.Gamma (halfWeight f) : ℝ)) : ℂ)

/-! ### Positive derivatives, short monomials and monomial profiles -/

open MeasureTheory

/-- `𝒟_{Δ,m} = ∫_1^∞ (log v / c_Δ)^m B_Δ(v) dv / v`. -/
noncomputable def positiveDerivativeIntegral (f : HolomorphicNewform) (Δ : ℤ) (m : ℕ) :
    ℂ :=
  ∫ v in Set.Ioi (1 : ℝ),
    (((Real.log v / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ v) / (v : ℂ)

/-- `R_{v,m}(Δ) = ∫_1^∞ η_cut(log w / (v c_-)) (log w / c_Δ)^m B_Δ(w) dw / w`. -/
noncomputable def shortMonomial (f : HolomorphicNewform) (D a₀ v : ℝ) (m : ℕ) (Δ : ℤ) : ℂ :=
  ∫ w in Set.Ioi (1 : ℝ),
    ((shortCutoff (Real.log w / (v * lowerLogScale f D a₀)) : ℝ) : ℂ) *
      ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ))

open scoped Classical in
/-- For `κ, c, c_-, v, n > 0`,
`W_{v,m}(c,n) = ∫_0^∞ ρ_cut(2 log(e^c x / n)/(v c_-) - 1) (log(e^c x / n)/c)^m dμ_κ(x)`;
on all other parameter tuples it is zero. -/
noncomputable def monomialProfile (κ c cmin v : ℝ) (m : ℕ) (n : ℝ) : ℝ :=
  if 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < v ∧ 0 < n then
    ∫ x in Set.Ioi (0 : ℝ),
      detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
        (Real.log (Real.exp c * x / n) / c) ^ m ∂(gammaMeasure κ)
  else 0

/-- `Y_v = ⌈C_+^ext e^{-v c_- / 2} L²⌉`. -/
noncomputable def numeratorLength (f : HolomorphicNewform) (D a₀ ae af v : ℝ) : ℕ :=
  ⌈extendedScale f D ae af * Real.exp (-(v * lowerLogScale f D a₀ / 2)) * logScale D ^ 2⌉₊

/-- `ϱ = 2^{-24}`. -/
noncomputable def orderFraction : ℝ := (2 : ℝ) ^ (-(24 : ℤ))

/-- `a_ρ = ρ (1/2 + log (2 / √ρ))`. -/
noncomputable def coefficientCost (ρ : ℝ) : ℝ :=
  ρ * (1 / 2 + Real.log (2 / Real.sqrt ρ))

/-! ### Monomial transfer profiles and envelope costs -/

/-- `𝖧_{v,m} = 𝒯_{Y_v} ((y, n) ↦ W_{v,m}(c_f(D, y), n))`, with `κ = κ_f` and
`c_- = lowerLogScale f D a₀`. -/
noncomputable def monomialTransferProfile (f : HolomorphicNewform) (D ae a₀ a₁ af v : ℝ)
    (m : ℕ) : ℝ → ℝ → ℂ :=
  transferLift ae a₀ a₁ af (numeratorLength f D a₀ ae af v)
    (fun y n => ((monomialProfile (halfWeight f) (logConductor f D y)
      (lowerLogScale f D a₀) v m n : ℝ) : ℂ))

/-- `𝖧_{u,w,m} = 𝒯_{Y_w} ((y, n) ↦ W_{w,m}(c_f(D, y), n) - W_{u,m}(c_f(D, y), n))`. -/
noncomputable def monomialBandTransferProfile (f : HolomorphicNewform)
    (D ae a₀ a₁ af u w : ℝ) (m : ℕ) : ℝ → ℝ → ℂ :=
  transferLift ae a₀ a₁ af (numeratorLength f D a₀ ae af w)
    (fun y n =>
      ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) w m n : ℝ) : ℂ) -
      ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) u m n : ℝ) : ℂ))

/-- `ℛ_ρ = √ρ` (used for `0 < ρ ≤ ϱ`). -/
noncomputable def coefficientRadius (ρ : ℝ) : ℝ := Real.sqrt ρ

/-- `B_ρ = a_ρ + 4 ρ²`. -/
noncomputable def envelopeCost (ρ : ℝ) : ℝ := coefficientCost ρ + 4 * ρ ^ 2

/-- `H_ρ(j) = ⌊ρ j⌋`. -/
noncomputable def degreeCutoff (ρ : ℝ) (j : ℕ) : ℕ := ⌊ρ * (j : ℝ)⌋₊

/-- `d_f(D, j, y) = δ c_f(D, y) - j`, where `δ = j / L`. -/
noncomputable def conductorDisplacement (f : HolomorphicNewform) (D : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  modelShift D j * logConductor f D y - j

/-! ### Radii, displacements and the negative cutoff -/

/-- `T_ρ := ℛ_ρ / 32`. -/
noncomputable def centralRadius (ρ : ℝ) : ℝ := coefficientRadius ρ / 32

/-- `d_Δ := δ c_Δ - j`, where `δ = j / L`. -/
noncomputable def nativeTwistDisplacement (f : HolomorphicNewform) (D : ℝ) (j : ℕ) (Δ : ℤ) : ℝ :=
  modelShift D j * nativeTwistLog f Δ - j

/-- `A := j + d_f(D, j, y)`. -/
noncomputable def scaledLogConductor (f : HolomorphicNewform) (D : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  j + conductorDisplacement f D j y

/-- `γ := c_- / c_f(D, y)`, with `c_- = c_f(D, a₀)`. -/
noncomputable def cutoffScaleRatio (f : HolomorphicNewform) (D a₀ y : ℝ) : ℝ :=
  lowerLogScale f D a₀ / logConductor f D y

/-- `𝒞_ker(u) := cpow (1 + u) (1/2) - 1`, using the total principal complex power. -/
noncomputable def rootCorrection (u : ℂ) : ℂ := Complex.cpow (1 + u) (1 / 2 : ℂ) - 1

/-- `ζ_-(t) := smoothTransition (t + 2)`. -/
noncomputable def negativeCutoff (t : ℝ) : ℝ := Real.smoothTransition (t + 2)

/-! ### Envelope slope, branch correction and rank offset -/

/-- `β := j / A`, where `A = j + d_f(D, j, y)` is the scaled log conductor. -/
noncomputable def envelopeSlope (f : HolomorphicNewform) (D : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  (j : ℝ) / scaledLogConductor f D j y

/-- `ℬ_ker(u) := 𝒞_ker(u) - (1/2) Log (1 + u)`, with `Log` the total principal complex
logarithm. -/
noncomputable def quadraticCorrection (u : ℂ) : ℂ :=
  rootCorrection u - Complex.log (1 + u) / 2

/-- `b_f := (3/4) log q_f + (3/2) log (k_f + 3)`. -/
noncomputable def rankOffset (f : HolomorphicNewform) : ℝ :=
  (3 / 4 : ℝ) * Real.log (level f) + (3 / 2 : ℝ) * Real.log ((weight f : ℝ) + 3)

/-! ### The derivative generating function -/

/-- `E_{j,d}(u) := exp (j ℬ_ker(u) + d 𝒞_ker(u))`. -/
noncomputable def derivativeGenerator (j : ℕ) (d u : ℂ) : ℂ :=
  Complex.exp ((j : ℂ) * quadraticCorrection u + d * rootCorrection u)

/-! ### Taylor coefficients of the generating function -/

/-- The Taylor coefficient `q_h(j,d) = E_{j,d}^{(h)}(0) / h!` of the generating function
`derivativeGenerator j d`. -/
noncomputable def detectorTaylorCoeff (j h : ℕ) (d : ℂ) : ℂ :=
  iteratedDeriv h (derivativeGenerator j d) 0 / (h.factorial : ℂ)

/-! ### Taylor polynomial and monomial coefficients -/

/-- `Q_{ρ,j,d}(u) = ∑_{h=0}^{H_ρ(j)} q_h(j,d) u^h`. -/
noncomputable def detectorTaylorPolynomial (ρ : ℝ) (j : ℕ) (d u : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), detectorTaylorCoeff j h d * u ^ h

/-- `b_a(j,d) = ∑_{h=a}^{H_ρ(j)} (-1)^{h-a} C(h,a) q_h(j,d)`. -/
noncomputable def detectorMonomialCoeff (ρ : ℝ) (j a : ℕ) (d : ℂ) : ℂ :=
  ∑ h ∈ Finset.Icc a (degreeCutoff ρ j),
    (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * detectorTaylorCoeff j h d

/-! ### Parameter polynomial, coefficient envelope and polynomial short integral -/

/-- `P^♯_{ρ,j,d}(s) = s^j Q_{ρ,j,d}(s² - 1)`. -/
noncomputable def parameterDetectorPolynomial (ρ : ℝ) (j : ℕ) (d s : ℂ) : ℂ :=
  s ^ j * detectorTaylorPolynomial ρ j d (s ^ 2 - 1)

/-- `U_{a,b}(D,j) = sup {|∂_y^b b_a(j, d_f(D,j,y))| : y ∈ I^ext}`, where `I^ext = [a_e, a_f]`
and `∂_y^b` is the `b`-th iterated real derivative in `y`. -/
noncomputable def coefficientEnvelope (f : HolomorphicNewform) (ρ D ae af : ℝ) (j a b : ℕ) : ℝ :=
  sSup ((fun y : ℝ =>
    ‖iteratedDeriv b
      (fun y' : ℝ => detectorMonomialCoeff ρ j a ((conductorDisplacement f D j y' : ℝ) : ℂ)) y‖) ''
    Set.Icc ae af)

/-- `R^P_{v,j}(Δ) = ∑_{h=0}^{H_ρ(j)} b_h(j, d_Δ) R_{v,j+2h}(Δ)`. -/
noncomputable def polynomialShort (f : HolomorphicNewform) (ρ D a₀ v : ℝ) (j : ℕ) (Δ : ℤ) : ℂ :=
  ∑ h ∈ Finset.range (degreeCutoff ρ j + 1),
    detectorMonomialCoeff ρ j h ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ) *
      shortMonomial f D a₀ v (j + 2 * h) Δ

/-! ### The detector polynomial and the pre-Gamma detector -/

/-- `P_{ρ,j,c}(s) := P^♯_{ρ,j,δc-j}(s)` where `δ = j / L` is the model shift. -/
noncomputable def detectorPolynomial (ρ D : ℝ) (j : ℕ) (c s : ℂ) : ℂ :=
  parameterDetectorPolynomial ρ j (((modelShift D j : ℝ) : ℂ) * c - (j : ℂ)) s

/-- `F_{0;ρ,j,d,γ,v}(r) := ρ_cut(2(1-r/(j+d))/(vγ) - 1) · P^♯_{ρ,j,d}(1 - r/(j+d))`. -/
noncomputable def preGammaDetector (ρ : ℝ) (j : ℕ) (d γ v r : ℝ) : ℂ :=
  ((detectorCutoff (2 * (1 - r / ((j : ℝ) + d)) / (v * γ) - 1) : ℝ) : ℂ) *
    parameterDetectorPolynomial ρ j (d : ℂ) (((1 - r / ((j : ℝ) + d) : ℝ)) : ℂ)

/-! ### The Gamma detector, polynomial profiles and the band kernel -/

/-- `F_Γ(t) := ∫_0^∞ F₀(t - δ log x) dμ_κ(x)`. -/
noncomputable def gammaDetector (F₀ : ℝ → ℂ) (κ δ t : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), F₀ (t - δ * Real.log x) ∂(gammaMeasure κ)

open scoped Classical in
/-- `W^P_{v,j}(c,n) := ∫_0^∞ ρ_cut(2 log(e^c x/n)/(v c₋) - 1) P_{ρ,j,c}(log(e^c x/n)/c) dμ_κ(x)`
for `κ, c, c₋, v, n > 0`, and `0` on all other parameter tuples. -/
noncomputable def polynomialProfile (ρ D κ c cmin v n : ℝ) (j : ℕ) : ℂ :=
  if 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < v ∧ 0 < n then
    ∫ x in Set.Ioi (0 : ℝ),
      ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) : ℝ) : ℂ) *
        detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ)
      ∂(gammaMeasure κ)
  else 0

/-- `𝒟^P_{Δ,j} := ∫_1^∞ P_{ρ,j,c_Δ}(log w / c_Δ) B_Δ(w) dw / w`. -/
noncomputable def polynomialDerivative (f : HolomorphicNewform) (ρ D : ℝ) (j : ℕ) (Δ : ℤ) : ℂ :=
  ∫ w in Set.Ioi (1 : ℝ),
    detectorPolynomial ρ D j (nativeTwistLog f Δ : ℂ)
        ((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) * heatSum f Δ w / (w : ℂ)

open scoped Classical in
/-- `k_c(x) := {η_cut(x/(u c₋)) - η_cut(x/(w c₋))} P_{ρ,j,c}(x/c) e^{-j x/(2L)}` for `x ≥ 0`,
and `0` for `x < 0`, where `L = log D`. -/
noncomputable def bandKernel (ρ D c cmin u w : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  if 0 ≤ x then
    (((shortCutoff (x / (u * cmin)) - shortCutoff (x / (w * cmin)) : ℝ) : ℂ)) *
      detectorPolynomial ρ D j (c : ℂ) ((x / c : ℝ) : ℂ) *
      ((Real.exp (-((j : ℝ) * x / (2 * logScale D))) : ℝ) : ℂ)
  else 0

/-! ### Fourier error, polynomial transfer profiles and polynomial sums -/

/-- `h_err(t) := ζ_-(t) e^{t/2} (F_Γ(t) - G e^{-t})`, where `FΓ` is the Gamma detector and
`G = G_f(D, j)` is the Gamma normalizer. -/
noncomputable def detectorError (FΓ : ℝ → ℂ) (G t : ℝ) : ℂ :=
  (negativeCutoff t : ℂ) * (Real.exp (t / 2) : ℂ) * (FΓ t - (G : ℂ) * (Real.exp (-t) : ℂ))

/-- `𝖧^P_{v,j} = 𝒯_{Y_v} ((y, n) ↦ W^P_{v,j}(c_f(D, y), n))`, with `κ = κ_f` and
`c_- = lowerLogScale f D a₀`. -/
noncomputable def polynomialTransferProfile (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af v : ℝ) (j : ℕ) : ℝ → ℝ → ℂ :=
  transferLift ae a₀ a₁ af (numeratorLength f D a₀ ae af v)
    (fun y n => polynomialProfile ρ D (halfWeight f) (logConductor f D y)
      (lowerLogScale f D a₀) v n j)

/-- `𝖧^P_{u,w,j} = 𝒯_{Y_w} ((y, n) ↦ W^P_{w,j}(c_f(D, y), n) - W^P_{u,j}(c_f(D, y), n))`. -/
noncomputable def polynomialBandTransferProfile (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ) : ℝ → ℝ → ℂ :=
  transferLift ae a₀ a₁ af (numeratorLength f D a₀ ae af w)
    (fun y n =>
      polynomialProfile ρ D (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) w n j -
      polynomialProfile ρ D (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) u n j)

/-- `S^{P,sm}_{v,j}(Δ) := 𝒟^P_{Δ,j} - R^P_{v,j}(Δ)`. -/
noncomputable def polynomialSmooth (f : HolomorphicNewform) (ρ D a₀ v : ℝ) (j : ℕ) (Δ : ℤ) : ℂ :=
  polynomialDerivative f ρ D j Δ - polynomialShort f ρ D a₀ v j Δ

/-- `S^{P,fin}_{v,j}(Δ) := ∑_{n=1}^{2Y_v} λ_f(n) χ_Δ(n) n^{-1/2} W^P_{v,j}(c_Δ, n) ψ_num(n/Y_v)`,
with `κ = κ_f`, `c_Δ = nativeTwistLog f Δ` and `c_- = lowerLogScale f D a₀`. -/
noncomputable def polynomialFinite (f : HolomorphicNewform) (ρ D a₀ ae af v : ℝ) (j : ℕ)
    (Δ : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
    ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
        (n : ℝ) j *
      ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ)

end AnalyticRankExpDecay
