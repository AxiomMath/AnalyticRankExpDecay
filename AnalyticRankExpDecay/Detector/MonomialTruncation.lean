module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.LogMoments
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Gamma-tail truncation of the monomial detector and the band kernel

The monomial detector involves the coefficient sums `∑_{n ≥ 1} λ_f(n) ξ(n) n^{-1/2} W_{v,m}(c, n)`
for Taylor degrees `268 ≤ m ≤ L/16`. This file proves the common gamma-tail truncation estimate: for
`D` above a fixed analytic threshold, truncating the monomial coefficient sum at `2 Y_v` costs at
most `C D^C e^{-L²/4}`, uniformly in the coefficient weights of modulus at most one. The proof
combines the Ramanujan–Petersson bound with `d₂(n) ≤ n`, an exponential bound for the monomial
profile `W_{v,m}(c, n)` beyond the numerator length, and a geometric-series estimate.

It then sets up the band kernel `J(s) = (ρ_cut(2s/A₁ - 1) - ρ_cut(2s/A₂ - 1)) s^m` and its halves:
uniform derivative bounds for `J`, differentiation under gamma integrals `∫ g(a + log x) dγ_κ(x)`
of kernels with bounded derivatives, and the expression of the monomial profile as such an
integral. They are used to bound the homogeneous monomial band seminorm
(`Detector/CompletedNorm`).

## Main results

* `monomial_truncation_error_le`: the common gamma-tail truncation estimate.
* `contDiff_integral_comp_add_log`, `iteratedDeriv_integral_comp_add_log`: a gamma integral of a
  kernel with bounded derivatives is smooth, and may be differentiated under the integral.
* `monomialBandKernel_iteratedDeriv_le`: `|J^{(r)}(s)| ≤ K_r (1 + m)^r A₂^m` for `1 ≤ A₁ ≤ A₂`.
* `monomialProfile_eq_integral_bandHalf`: the monomial profile as a gamma integral of a half of
  the band kernel.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 9.1 (truncation and derivative
  estimates).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter MeasureTheory Finset

open scoped Topology

/-! ### The gamma-tail truncation error -/

/-- `d₂(n) ≤ n`: a pair `(a, b)` with `a b = n` is determined by `a ∈ [1, n]`. -/
private lemma divisorFunction_two_le_self (n : ℕ) : divisorFunction 2 n ≤ n := by
  classical
  unfold divisorFunction
  split_ifs with hn
  · exact Nat.zero_le _
  · calc
      ((Fintype.piFinset (fun _ : Fin 2 => Finset.Icc 1 n)).filter
          (fun a => ∏ i, a i = n)).card ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin 2 → ℕ => a 0)
        · intro a ha
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at ha
          exact ha.1 0
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset,
            Fin.prod_univ_two] at ha hb
          have hab' : a 0 = b 0 := hab
          have ha0 : 0 < a 0 := (Finset.mem_Icc.mp (ha.1 0)).1
          have h1 : a 1 = b 1 := by
            have : a 0 * a 1 = a 0 * b 1 := by rw [ha.2]; rw [hab']; exact hb.2.symm
            exact Nat.eq_of_mul_eq_mul_left ha0 this
          funext i
          fin_cases i
          · exact hab'
          · exact h1
      _ = n := by simp

/-- A finite sum over `[1, N]` as a sum over `range N` shifted by one. -/
private lemma sum_Icc_one_eq_sum_range (F : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, F n = ∑ k ∈ Finset.range N, F (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- `∑_{k ≥ 0} (k + 1) e^{-(k+1)/A} ≤ 2A (1 + 2A)` for `A > 0`, with summability. -/
private lemma summable_and_tsum_nat_mul_exp_le {A : ℝ} (hA : 0 < A) :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A))) ∧
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A)) ≤
        2 * A * (1 + 2 * A) := by
  set r : ℝ := Real.exp (-(1 / (2 * A))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h0 : 0 < 1 / (2 * A) := by positivity
    have h1 : Real.exp (-(1 / (2 * A))) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at h1
    rw [hr]; exact h1
  have hgeo : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hterm : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A)) ≤
      2 * A * r ^ k := by
    intro k
    set y : ℝ := ((k + 1 : ℕ) : ℝ) / (2 * A) with hy
    have hy0 : 0 ≤ y := by positivity
    have hyexp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have h2y : ((k + 1 : ℕ) : ℝ) = 2 * A * y := by rw [hy]; field_simp
    have hsplit : (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A)) =
        2 * A * (y * Real.exp (-y)) * Real.exp (-y) := by
      have hexp2 : Real.exp (-(((k + 1 : ℕ) : ℝ) / A)) = Real.exp (-y) * Real.exp (-y) := by
        rw [← Real.exp_add]
        congr 1
        rw [h2y]
        field_simp
        ring
      rw [hexp2]
      nth_rewrite 1 [h2y]
      ring
    have hye : y * Real.exp (-y) ≤ 1 := by
      rw [Real.exp_neg]
      rw [mul_inv_le_iff₀ (Real.exp_pos y)]
      linarith
    have hrk : Real.exp (-y) ≤ r ^ k := by
      rw [hr, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [hy]
      push_cast
      have h2A : 0 < 2 * A := by positivity
      rw [show (k : ℝ) * -(1 / (2 * A)) = -((k : ℝ) / (2 * A)) by ring]
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ h2A.le
      linarith
    rw [hsplit]
    have h2A0 : 0 ≤ 2 * A := by positivity
    have hexp0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
    calc
      2 * A * (y * Real.exp (-y)) * Real.exp (-y) ≤ 2 * A * 1 * Real.exp (-y) := by
        gcongr
      _ ≤ 2 * A * 1 * r ^ k := by gcongr
      _ = 2 * A * r ^ k := by ring
  have hnonneg : ∀ k : ℕ, 0 ≤ (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A)) :=
    fun k => by positivity
  have hsum : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A))) :=
    Summable.of_nonneg_of_le hnonneg hterm (hgeo.mul_left (2 * A))
  refine ⟨hsum, ?_⟩
  calc
    ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A))
        ≤ ∑' k : ℕ, 2 * A * r ^ k := hsum.tsum_le_tsum hterm (hgeo.mul_left (2 * A))
    _ = 2 * A * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ 2 * A * (1 + 2 * A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      set u : ℝ := 1 / (2 * A) with hu
      have hu0 : 0 < u := by positivity
      have h1r : 0 < 1 - r := by linarith
      have hbound : r * (1 + u) ≤ 1 := by
        have hru : r = Real.exp (-u) := by rw [hr]
        rw [hru]
        have := Real.add_one_le_exp u
        rw [Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos u)]
        linarith
      rw [inv_le_iff_one_le_mul₀ h1r]
      have h2Au : 2 * A * u = 1 := by rw [hu]; field_simp
      nlinarith [h2Au, hbound]

/-- For `κ > 0` the profile `W_{v,m}(c, n)` with `m ≤ c` and `n ≥ 1` is at most
`K e^{-x₀/2}`, `x₀ = n e^{v c₋/2} / e^c`, with `K` depending only on `κ`: the cutoff vanishes for
`x ≤ x₀`, and on `x > x₀` the monomial is at most `1 + x`. -/
private lemma monomialProfile_abs_le_exp {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c cmin v n : ℝ) (m : ℕ), 0 < c → 0 < cmin → 0 < v → 1 ≤ n →
      (m : ℝ) ≤ c →
      |monomialProfile κ c cmin v m n| ≤
        K * Real.exp (-(n * Real.exp (v * cmin / 2) / Real.exp c / 2)) := by
  set μ : MeasureTheory.Measure ℝ := (gammaMeasure κ).restrict (Set.Ioi 0) with hμ
  set K : ℝ := ∫ x, (1 + x) * Real.exp (x / 2) ∂μ with hK
  have hint : MeasureTheory.Integrable (fun x : ℝ => (1 + x) * Real.exp (x / 2)) μ := by
    apply GammaLaw.integrable_of_density hκ
    have i1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := κ - 1) (p := 1) (b := 1 / 2)
      (by linarith) one_pos (by norm_num)
    have i2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := κ) (p := 1) (b := 1 / 2)
      (by linarith) one_pos (by norm_num)
    have i3 : MeasureTheory.IntegrableOn (fun x : ℝ => 1 / Real.Gamma κ *
        (x ^ (κ - 1) * Real.exp (-(1 / 2) * x ^ (1 : ℝ)) +
          x ^ κ * Real.exp (-(1 / 2) * x ^ (1 : ℝ)))) (Set.Ioi 0) :=
      (i1.add i2).const_mul (1 / Real.Gamma κ)
    refine MeasureTheory.IntegrableOn.congr_fun i3 ?_ measurableSet_Ioi
    intro x hx
    have hx : 0 < x := hx
    simp only [GammaLaw.density, ite_eq_left hx, Real.rpow_one, Real.rpow_eq_pow]
    have hxk : x ^ κ = x ^ (κ - 1) * x := by
      rw [← Real.rpow_add_one hx.ne']; ring_nf
    have he : Real.exp (-(1 / 2) * x) = Real.exp (-x) * Real.exp (x / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hxk, he]
    field_simp
  have hK0 : 0 ≤ K := by
    rw [hK, hμ]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx : 0 < x := hx
    positivity
  refine ⟨K, hK0, ?_⟩
  intro c cmin v n m hc hcmin hv hn hmc
  have hnpos : 0 < n := by linarith
  unfold monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcmin, hv, hnpos⟩]
  set x₀ : ℝ := n * Real.exp (v * cmin / 2) / Real.exp c with hx₀
  have hbound : ∀ᵐ x ∂μ, ‖detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
        (Real.log (Real.exp c * x / n) / c) ^ m‖ ≤
      Real.exp (-(x₀ / 2)) * ((1 + x) * Real.exp (x / 2)) := by
    rw [hμ, MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine MeasureTheory.ae_of_all _ (fun x hx => ?_)
    have hx : 0 < x := hx
    have hR0 : 0 ≤ Real.exp (-(x₀ / 2)) * ((1 + x) * Real.exp (x / 2)) := by positivity
    set a : ℝ := 2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1 with ha
    by_cases ha0 : a ≤ 0
    · rw [show detectorCutoff a = 0 from Real.smoothTransition.zero_of_nonpos ha0, zero_mul,
        norm_zero]
      exact hR0
    · push Not at ha0
      have hq : 0 < Real.exp c * x / n := by positivity
      have hvc : 0 < v * cmin := mul_pos hv hcmin
      have hlog : v * cmin / 2 < Real.log (Real.exp c * x / n) := by
        have h1 : 1 < 2 * Real.log (Real.exp c * x / n) / (v * cmin) := by linarith
        rw [lt_div_iff₀ hvc] at h1
        linarith
      have hexp : Real.exp (v * cmin / 2) < Real.exp c * x / n :=
        (Real.lt_log_iff_exp_lt hq).mp hlog
      have hxx₀ : x₀ < x := by
        rw [hx₀, div_lt_iff₀ (Real.exp_pos c)]
        rw [lt_div_iff₀ hnpos] at hexp
        linarith [hexp]
      set s : ℝ := Real.log (Real.exp c * x / n) / c with hs
      have hspos : 0 < s := div_pos (by linarith) hc
      have hsm : s ^ m ≤ 1 + x := by
        by_cases hs1 : s ≤ 1
        · have := pow_le_one₀ (n := m) hspos.le hs1
          linarith
        · push Not at hs1
          have h1 : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
          have h2 : s ^ m ≤ Real.exp (s - 1) ^ m := pow_le_pow_left₀ hspos.le h1 m
          have h3 : Real.exp (s - 1) ^ m = Real.exp (m * (s - 1)) := (Real.exp_nat_mul _ _).symm
          have h4 : (m : ℝ) * (s - 1) ≤ c * (s - 1) :=
            mul_le_mul_of_nonneg_right hmc (by linarith)
          have h5 : c * (s - 1) = Real.log (Real.exp c * x / n) - c := by
            rw [hs]; field_simp
          have h6 : Real.exp (Real.log (Real.exp c * x / n) - c) = x / n := by
            rw [Real.exp_sub, Real.exp_log hq]; field_simp
          have h7 : x / n ≤ x := div_le_self hx.le hn
          calc
            s ^ m ≤ Real.exp (m * (s - 1)) := h3 ▸ h2
            _ ≤ Real.exp (c * (s - 1)) := Real.exp_le_exp.mpr h4
            _ = x / n := by rw [h5, h6]
            _ ≤ 1 + x := by linarith
      have hρ : |detectorCutoff a| ≤ 1 := by
        unfold detectorCutoff
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hexp1 : 1 ≤ Real.exp (-(x₀ / 2)) * Real.exp (x / 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hspos m)]
      calc
        |detectorCutoff a| * s ^ m ≤ 1 * (1 + x) :=
          mul_le_mul hρ hsm (pow_pos hspos m).le zero_le_one
        _ = (1 + x) * 1 := by ring
        _ ≤ (1 + x) * (Real.exp (-(x₀ / 2)) * Real.exp (x / 2)) :=
          mul_le_mul_of_nonneg_left hexp1 (by linarith)
        _ = _ := by ring
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul _) hbound).trans ?_
  rw [MeasureTheory.integral_const_mul, mul_comm]

/-- For `D > 0` and `a_e ≤ a_f`, the extended scale is the conductor scale at `a_f`. -/
private lemma extendedScale_eq_conductorScale (f : HolomorphicNewform) {D ae af : ℝ}
    (hD : 0 < D) (haeaf : ae ≤ af) :
    extendedScale f D ae af = conductorScale f D af := by
  unfold extendedScale
  apply IsGreatest.csSup_eq
  refine ⟨⟨af, ⟨haeaf, le_rfl⟩, rfl⟩, ?_⟩
  rintro b ⟨y, hy, rfl⟩
  unfold conductorScale
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (Real.sqrt_nonneg _) hD.le)

/-- **Common gamma-tail truncation.** For `D` above the fixed analytic threshold, `268 ≤ m ≤ L/16`
and `0 < v ≤ 1/2`, for every `y ∈ I^ext` and every coefficient-weight sequence `ξ` of modulus at
most one (character values `χ_Δ(n)` and multiplicative model values are such sequences), the error
of truncating the monomial coefficient sum
`∑_{n ≥ 1} λ_f(n) ξ(n) n^{-1/2} W_{v,m}(c_f(D, y), n)` to the finite sum
`∑_{n = 1}^{2 Y_v} λ_f(n) ξ(n) n^{-1/2} W_{v,m}(c_f(D, y), n) ψ_num(n / Y_v)` is at most
`C D^C e^{-L²/4}`. -/
theorem monomial_truncation_error_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {ae a₀ af : ℝ} (hae : 0 < ae)
    (h0 : ae < a₀) (h1 : a₀ < af) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y ∈ Set.Icc ae af, ∀ ξ : ℕ → ℂ, (∀ n, ‖ξ n‖ ≤ 1) →
        ‖(∑' n : ℕ,
            ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * ξ (n + 1) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) v m
                ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) -
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) v m
                (n : ℝ) : ℝ) : ℂ) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ)‖ ≤
          C * D ^ C * Real.exp (-(logScale D ^ 2 / 4)) := by
  classical
  have ha₀ : 0 < a₀ := lt_trans hae h0
  have haf : 0 < af := lt_trans ha₀ h1
  have haeaf : ae ≤ af := (lt_trans h0 h1).le
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  obtain ⟨K₁, hK₁0, hK₁⟩ := monomialProfile_abs_le_exp hκ
  obtain ⟨D₁, Cs, hscale⟩ := logConductor_sub_logScale_le f hae (af := af)
  have hlevel_pos : (0 : ℝ) < (level f : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) f.one_le_q)
  set Csc : ℝ := Real.sqrt (level f : ℝ) / (2 * Real.pi) with hCsc
  have hCsc0 : 0 < Csc := div_pos (Real.sqrt_pos.mpr hlevel_pos) (by positivity)
  set Cext : ℝ := Csc * af with hCext
  have hCext0 : 0 < Cext := mul_pos hCsc0 haf
  set K' : ℝ := K₁ * (8 * Cext * (1 + 8 * Cext)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨max D₁ (Real.exp (2 * |Cs| + 2)), max 2 K', by positivity, ?_⟩
  intro D hD m _hm268 hmL v hv _hv2 y hy ξ hξ
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hDexp : Real.exp (2 * |Cs| + 2) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDexp
  have hDone : 1 ≤ D := le_trans (Real.one_le_exp (by positivity)) hDexp
  have hL : 2 * |Cs| + 2 ≤ logScale D := by
    unfold logScale
    rw [← Real.log_exp (2 * |Cs| + 2)]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hCs := abs_nonneg Cs
  have hc : logScale D - |Cs| ≤ logConductor f D y := by
    have h := hscale D hD1 y hy
    have := (abs_le.mp (h.trans (le_abs_self Cs))).1
    linarith
  have hcm : logScale D - |Cs| ≤ lowerLogScale f D a₀ := by
    have h := hscale D hD1 a₀ ⟨h0.le, h1.le⟩
    have := (abs_le.mp (h.trans (le_abs_self Cs))).1
    unfold lowerLogScale
    linarith
  set L : ℝ := logScale D with hLdef
  set c : ℝ := logConductor f D y with hcdef
  set cm : ℝ := lowerLogScale f D a₀ with hcmdef
  have hcpos : 0 < c := by linarith
  have hcmpos : 0 < cm := by linarith
  have hmc : (m : ℝ) ≤ c := hmL.trans (by linarith)
  -- scales
  have hEeq : extendedScale f D ae af = Cext * D := by
    rw [extendedScale_eq_conductorScale f hDpos haeaf]
    unfold conductorScale; rw [hCext, hCsc]; ring
  have hexpc : Real.exp c ≤ extendedScale f D ae af := by
    have hy0 : 0 < y := lt_of_lt_of_le hae hy.1
    have hcs : 0 < conductorScale f D y := by unfold conductorScale; positivity
    rw [hcdef, logConductor, Real.exp_log hcs, extendedScale_eq_conductorScale f hDpos haeaf]
    unfold conductorScale
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (Real.sqrt_nonneg _) hDpos.le)
  set E : ℝ := extendedScale f D ae af with hEdef
  have hEpos : 0 < E := by rw [hEeq]; positivity
  set Y : ℕ := numeratorLength f D a₀ ae af v with hYdef
  have hY : E * Real.exp (-(v * cm / 2)) * L ^ 2 ≤ (Y : ℝ) := by
    rw [hYdef]; unfold numeratorLength; exact Nat.le_ceil _
  set A : ℝ := 4 * E with hA
  have hApos : 0 < A := by positivity
  set W : ℕ → ℝ := fun n => monomialProfile (halfWeight f) c cm v m (n : ℝ) with hW
  set T : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
      ((((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((W n : ℝ) : ℂ) with hT
  set Kc : ℝ := K₁ * Real.exp (-(L ^ 2 / 4)) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hTb : ∀ n : ℕ, 1 ≤ n → (Y : ℝ) < n →
      ‖T n‖ ≤ Kc * ((n : ℝ) * Real.exp (-((n : ℝ) / A))) := by
    intro n hn hYn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlam : |normalizedHeckeCoeff f n| ≤ (n : ℝ) :=
      (abs_normalizedHeckeCoeff_le_divisorFunction hRP f n hn).trans
          (by exact_mod_cast divisorFunction_two_le_self n)
    have hpow : |(n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hWb := hK₁ c cm v n m hcpos hcmpos hv hn1 hmc
    set x₀ : ℝ := (n : ℝ) * Real.exp (v * cm / 2) / Real.exp c with hx₀
    have hev : 1 ≤ Real.exp (v * cm / 2) := Real.one_le_exp (by positivity)
    have hprod : E * L ^ 2 < (n : ℝ) * Real.exp (v * cm / 2) := by
      have h := lt_of_le_of_lt hY hYn
      have hee : Real.exp (-(v * cm / 2)) * Real.exp (v * cm / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have := mul_lt_mul_of_pos_right h (Real.exp_pos (v * cm / 2))
      calc
        E * L ^ 2 = E * Real.exp (-(v * cm / 2)) * L ^ 2 * Real.exp (v * cm / 2) := by
          rw [show E * Real.exp (-(v * cm / 2)) * L ^ 2 * Real.exp (v * cm / 2) =
            E * L ^ 2 * (Real.exp (-(v * cm / 2)) * Real.exp (v * cm / 2)) by ring, hee, mul_one]
        _ < _ := this
    have hx₀E : (n : ℝ) * Real.exp (v * cm / 2) / E ≤ x₀ := by
      rw [hx₀]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos c) hexpc
    have hx₀L : L ^ 2 ≤ x₀ := by
      refine le_trans ?_ hx₀E
      rw [le_div_iff₀ hEpos]; linarith
    have hx₀n : (n : ℝ) / E ≤ x₀ := by
      refine le_trans ?_ hx₀E
      apply div_le_div_of_nonneg_right _ hEpos.le
      nlinarith
    have hexpo : -(x₀ / 2) ≤ -(L ^ 2 / 4) + -((n : ℝ) / A) := by
      have : (n : ℝ) / A = ((n : ℝ) / E) / 4 := by rw [hA]; field_simp
      rw [this]; linarith
    have hWb' : |W n| ≤ Kc * Real.exp (-((n : ℝ) / A)) := by
      refine hWb.trans ?_
      rw [hKc, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) hK₁0
    have hnormT : ‖T n‖ =
        |normalizedHeckeCoeff f n| * ‖ξ n‖ * |(n : ℝ) ^ (-(1 / 2 : ℝ))| * |W n| := by
      simp only [hT, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormT]
    have hξn := hξ n
    calc
      |normalizedHeckeCoeff f n| * ‖ξ n‖ * |(n : ℝ) ^ (-(1 / 2 : ℝ))| * |W n|
          ≤ (n : ℝ) * 1 * 1 * (Kc * Real.exp (-((n : ℝ) / A))) := by
            gcongr
      _ = Kc * ((n : ℝ) * Real.exp (-((n : ℝ) / A))) := by ring
  -- the truncated sum as a series
  set ψ : ℕ → ℝ := fun n => numeratorCutoff ((n : ℝ) / (Y : ℝ)) with hψ
  set G : ℕ → ℂ := fun k =>
    if k + 1 ≤ 2 * Y then T (k + 1) * ((ψ (k + 1) : ℝ) : ℂ) else 0 with hG
  have hfin : ∑ n ∈ Finset.Icc 1 (2 * Y), T n * ((ψ n : ℝ) : ℂ) = ∑' k : ℕ, G k := by
    rw [sum_Icc_one_eq_sum_range, tsum_eq_sum (s := Finset.range (2 * Y))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [hG]; rw [ite_eq_left (by omega)]
    · intro k hk
      rw [Finset.mem_range] at hk
      simp only [hG]; rw [ite_eq_right (by omega)]
  have hGsum : Summable G := summable_of_ne_finset_zero (s := Finset.range (2 * Y)) (by
      intro k hk; rw [Finset.mem_range] at hk; simp only [hG]; rw [ite_eq_right (by omega)])
  set B : ℕ → ℝ := fun k =>
    Kc * ((((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A))) with hB
  obtain ⟨hS1, hS2⟩ := summable_and_tsum_nat_mul_exp_le hApos
  have hBsum : HasSum B
      (Kc * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / A))) :=
    (hS1.hasSum).mul_left Kc
  set Er : ℕ → ℂ := fun k => T (k + 1) - G k with hEr
  have hEb : ∀ k, ‖Er k‖ ≤ B k := by
    intro k
    have hB0 : 0 ≤ B k := by simp only [hB]; positivity
    by_cases hkY : k + 1 ≤ Y
    · have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
      have hψ1 : ψ (k + 1) = 1 := by
        simp only [hψ, numeratorCutoff]
        have : ((k + 1 : ℕ) : ℝ) / (Y : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hYpos]; exact_mod_cast hkY
        rw [Real.smoothTransition.zero_of_nonpos this]; ring
      have : Er k = 0 := by
        simp only [hEr, hG]; rw [ite_eq_left (by omega), hψ1]; simp
      rw [this, norm_zero]; exact hB0
    · push Not at hkY
      have hYn : (Y : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkY
      have hT' := hTb (k + 1) (by omega) hYn
      have hTE : ‖Er k‖ ≤ ‖T (k + 1)‖ := by
        simp only [hEr, hG]
        split_ifs with h2
        · rw [show T (k + 1) - T (k + 1) * ((ψ (k + 1) : ℝ) : ℂ) =
              T (k + 1) * ((1 - ψ (k + 1) : ℝ) : ℂ) by push_cast; ring]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h01 : |1 - ψ (k + 1)| ≤ 1 := by
            simp only [hψ, numeratorCutoff, sub_sub_cancel]
            rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
            exact Real.smoothTransition.le_one _
          calc
            ‖T (k + 1)‖ * |1 - ψ (k + 1)| ≤ ‖T (k + 1)‖ * 1 :=
              mul_le_mul_of_nonneg_left h01 (norm_nonneg _)
            _ = _ := mul_one _
        · rw [sub_zero]
      exact hTE.trans (by simpa [hB] using hT')
  have hErsum : Summable Er := Summable.of_norm_bounded hBsum.summable hEb
  have hTsum : Summable (fun k : ℕ => T (k + 1)) :=
    (hErsum.add hGsum).congr (fun k => by simp [hEr])
  have herr : (∑' k : ℕ, T (k + 1)) - ∑' k : ℕ, G k = ∑' k : ℕ, Er k :=
    (hTsum.tsum_sub hGsum).symm
  have hmain : ‖∑' k : ℕ, Er k‖ ≤ Kc * (2 * A * (1 + 2 * A)) :=
    (tsum_of_norm_bounded hBsum hEb).trans (mul_le_mul_of_nonneg_left hS2 hKc0)
  change ‖(∑' k : ℕ, T (k + 1)) - ∑ n ∈ Finset.Icc 1 (2 * Y), T n * ((ψ n : ℝ) : ℂ)‖ ≤ _
  rw [hfin, herr]
  refine hmain.trans ?_
  have hA' : A = 4 * Cext * D := by rw [hA, hEeq]; ring
  have hpoly : 2 * A * (1 + 2 * A) ≤ (8 * Cext * (1 + 8 * Cext)) * D ^ 2 := by
    rw [hA']
    nlinarith [mul_nonneg (mul_nonneg hCext0.le hDpos.le) (sub_nonneg.mpr hDone)]
  have hD2 : D ^ 2 ≤ D ^ (max 2 K') := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hDone (by exact_mod_cast le_max_left 2 K')
  have hexp0 : 0 ≤ Real.exp (-(L ^ 2 / 4)) := (Real.exp_pos _).le
  calc
    Kc * (2 * A * (1 + 2 * A)) ≤ Kc * ((8 * Cext * (1 + 8 * Cext)) * D ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly hKc0
    _ = K' * D ^ 2 * Real.exp (-(L ^ 2 / 4)) := by rw [hKc, hK']; ring
    _ ≤ max 2 K' * D ^ (max 2 K') * Real.exp (-(L ^ 2 / 4)) := by
      apply mul_le_mul_of_nonneg_right _ hexp0
      exact mul_le_mul (le_max_right _ _) hD2 (sq_nonneg _) (by positivity)

/-! ### The band kernel and gamma integrals of kernels with bounded derivatives -/

/-- `g` is smooth with every derivative bounded. -/
def HasBoundedDerivs (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ r : ℕ, ∃ M : ℝ, ∀ s, |iteratedDeriv r g s| ≤ M

private lemma HasBoundedDerivs.deriv {g : ℝ → ℝ} (hg : HasBoundedDerivs g) :
    HasBoundedDerivs (deriv g) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hg.1).2, fun r => ?_⟩
  obtain ⟨M, hM⟩ := hg.2 (r + 1)
  exact ⟨M, fun s => by simpa [iteratedDeriv_succ'] using hM s⟩

/-- Differentiation under a gamma integral of a kernel with bounded derivatives. -/
private lemma hasDerivAt_integral_comp_add_log {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ}
    (hg : HasBoundedDerivs g) (a₀ : ℝ) :
    HasDerivAt (fun a => ∫ x, g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0)))
      (∫ x, deriv g (a₀ + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0))) a₀ := by
  set ν : Measure ℝ := (gammaMeasure κ).restrict (Set.Ioi 0) with hν
  have : IsFiniteMeasure ν := GammaLaw.isFiniteMeasure_restrict hκ
  obtain ⟨M₀, hM₀⟩ := hg.2 0
  obtain ⟨M₁, hM₁⟩ := hg.2 1
  have hgc : Continuous g := hg.1.continuous
  have hg'c : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg.1).2.continuous
  have hmeas : ∀ φ : ℝ → ℝ, Continuous φ → ∀ a : ℝ,
      AEStronglyMeasurable (fun x => φ (a + Real.log x)) ν := fun φ hφ a =>
    (hφ.measurable.comp (measurable_const.add Real.measurable_log)).aestronglyMeasurable
  have hint : Integrable (fun x => g (a₀ + Real.log x)) ν := by
    refine (integrable_const M₀).mono (hmeas g hgc a₀) (ae_of_all _ fun x => ?_)
    have := hM₀ (a₀ + Real.log x)
    simp only [iteratedDeriv_zero] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact this.trans (le_abs_self _)
  have hdiff : Differentiable ℝ g := hg.1.differentiable (by simp)
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun a x => g (a + Real.log x)) (F' := fun a x => deriv g (a + Real.log x))
    (x₀ := a₀) (s := Set.univ) (bound := fun _ => M₁) Filter.univ_mem
    (Filter.Eventually.of_forall (fun a => hmeas g hgc a)) hint (hmeas _ hg'c a₀)
    (ae_of_all _ fun x a _ => by
      have := hM₁ (a + Real.log x)
      simpa [iteratedDeriv_one, Real.norm_eq_abs] using this)
    (integrable_const M₁)
    (ae_of_all _ fun x a _ => by
      have h1 := (hdiff (a + Real.log x)).hasDerivAt
      have h2 := h1.comp a ((hasDerivAt_id a).add_const (Real.log x))
      simpa [Function.comp_def] using h2)
  exact h

/-- Iterated differentiation under a gamma integral of a kernel with bounded derivatives. -/
lemma iteratedDeriv_integral_comp_add_log {κ : ℝ} (hκ : 0 < κ) :
    ∀ (j : ℕ) {g : ℝ → ℝ}, HasBoundedDerivs g →
      iteratedDeriv j (fun a => ∫ x, g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0)))
        = fun a => ∫ x, iteratedDeriv j g (a + Real.log x)
            ∂((gammaMeasure κ).restrict (Set.Ioi 0))
  | 0, g, _ => by simp
  | j + 1, g, hg => by
    rw [iteratedDeriv_succ']
    have hd : deriv (fun a => ∫ x, g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0)))
        = fun a => ∫ x, deriv g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0)) :=
      funext fun a => (hasDerivAt_integral_comp_add_log hκ hg a).deriv
    rw [hd, iteratedDeriv_integral_comp_add_log hκ j hg.deriv]
    funext a
    simp only [iteratedDeriv_succ']

/-- A gamma integral of a kernel with bounded derivatives is smooth. -/
lemma contDiff_integral_comp_add_log {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ} (hg : HasBoundedDerivs g) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun a => ∫ x, g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0))) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g with
  | zero =>
      apply contDiff_zero.mpr
      apply (Differentiable.continuous (𝕜 := ℝ))
      intro a
      exact (hasDerivAt_integral_comp_add_log hκ hg a).differentiableAt
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun a => (hasDerivAt_integral_comp_add_log hκ hg a).differentiableAt, by simp, ?_⟩
      have hd : deriv (fun a => ∫ x, g (a + Real.log x)
          ∂((gammaMeasure κ).restrict (Set.Ioi 0))) =
          fun a => ∫ x, deriv g (a + Real.log x) ∂((gammaMeasure κ).restrict (Set.Ioi 0)) :=
        funext fun a => (hasDerivAt_integral_comp_add_log hκ hg a).deriv
      rw [hd]
      exact ih hg.deriv

/-- The band kernel `J(s) = (ρ_cut(2s/A₁ - 1) - ρ_cut(2s/A₂ - 1)) s^m`. -/
noncomputable def monomialBandKernel (A₁ A₂ : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  (detectorCutoff (2 * s / A₁ - 1) - detectorCutoff (2 * s / A₂ - 1)) * s ^ m

private lemma contDiff_detectorCutoff_rescale (A : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => detectorCutoff (2 * t / A - 1)) :=
  detectorCutoff_contDiff.comp (((contDiff_const.mul contDiff_id).div_const A).sub contDiff_const)

private lemma monomialBandKernel_contDiff (A₁ A₂ : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (monomialBandKernel A₁ A₂ m) :=
  ((contDiff_detectorCutoff_rescale A₁).sub (contDiff_detectorCutoff_rescale A₂)).mul
      (contDiff_id.pow m)

private lemma iteratedDeriv_detectorCutoff_rescale (p : ℕ) {A : ℝ} (hA : A ≠ 0) (s : ℝ) :
    iteratedDeriv p (fun t : ℝ => detectorCutoff (2 * t / A - 1)) s =
      (2 / A) ^ p * iteratedDeriv p detectorCutoff ((2 / A) * s - 1) := by
  have : (fun t : ℝ => detectorCutoff (2 * t / A - 1)) =
      fun t : ℝ => detectorCutoff ((2 / A) * t - 1) := by
    funext t; rw [div_mul_eq_mul_div]
  rw [this, detectorCutoff_scaled_iteratedDeriv p A hA s]

/-- The derivatives of `ρ_cut` vanish to the left of `0`. -/
private lemma iteratedDeriv_detectorCutoff_of_neg (p : ℕ) {t : ℝ} (ht : t < 0) :
    iteratedDeriv p detectorCutoff t = 0 := by
  have he : Set.EqOn detectorCutoff (fun _ : ℝ => 0) (Set.Iio 0) := fun x hx =>
    detectorCutoff_eq_zero (le_of_lt hx)
  rw [he.iteratedDeriv_of_isOpen isOpen_Iio p ht]
  simp

/-- The derivatives of `ρ_cut` to the right of `1` are those of the constant `1`. -/
private lemma iteratedDeriv_detectorCutoff_of_one_lt (p : ℕ) {t : ℝ} (ht : 1 < t) :
    iteratedDeriv p detectorCutoff t = if p = 0 then 1 else 0 := by
  have he : Set.EqOn detectorCutoff (fun _ : ℝ => 1) (Set.Ioi 1) := fun x hx =>
    detectorCutoff_eq_one (le_of_lt hx)
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi p ht, iteratedDeriv_const]

/-- Uniform derivative bounds for the band kernel: `|J^{(r)}(s)| ≤ K_r (1+m)^r A₂^m` for
`1 ≤ A₁ ≤ A₂`, with `K_r` depending only on `r`. -/
lemma monomialBandKernel_iteratedDeriv_le (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A₁ A₂ : ℝ) (m : ℕ) (s : ℝ), 1 ≤ A₁ → A₁ ≤ A₂ →
      |iteratedDeriv r (monomialBandKernel A₁ A₂ m) s| ≤ K * (1 + (m : ℝ)) ^ r * A₂ ^ m := by
  choose B hBpos hB using detectorCutoff_iteratedDeriv_bounded
  refine ⟨∑ p ∈ range (r + 1), (r.choose p : ℝ) * (2 * 2 ^ p * B p),
    sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (hBpos p).le), ?_⟩
  intro A₁ A₂ m s h1 h12
  have hA₁ : 0 < A₁ := by linarith
  have hA₂ : 0 < A₂ := by linarith
  set P : ℝ → ℝ := fun t => detectorCutoff (2 * t / A₁ - 1) - detectorCutoff (2 * t / A₂ - 1)
    with hPdef
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := (contDiff_detectorCutoff_rescale A₁).sub
      (contDiff_detectorCutoff_rescale A₂)
  have hleib : iteratedDeriv r (monomialBandKernel A₁ A₂ m) s =
      ∑ p ∈ range (r + 1), (r.choose p : ℝ) * iteratedDeriv p P s *
        iteratedDeriv (r - p) (fun t : ℝ => t ^ m) s := by
    have hPa : ContDiffAt ℝ r P s :=
      (hP.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
    have hpa : ContDiffAt ℝ r (fun t : ℝ => t ^ m) s := (contDiff_id.pow m).contDiffAt
    rw [show monomialBandKernel A₁ A₂ m = fun t => P t * t ^ m from rfl]
    exact iteratedDeriv_fun_mul hPa hpa
  have hdP : ∀ p : ℕ, iteratedDeriv p P s =
      (2 / A₁) ^ p * iteratedDeriv p detectorCutoff ((2 / A₁) * s - 1) -
        (2 / A₂) ^ p * iteratedDeriv p detectorCutoff ((2 / A₂) * s - 1) := by
    intro p
    rw [hPdef, iteratedDeriv_fun_sub
      ((contDiff_detectorCutoff_rescale A₁).of_le
          (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤))).contDiffAt
      ((contDiff_detectorCutoff_rescale A₂).of_le
          (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤))).contDiffAt,
      iteratedDeriv_detectorCutoff_rescale p hA₁.ne' s,
      iteratedDeriv_detectorCutoff_rescale p hA₂.ne' s]
  have hX0 : 0 ≤ (1 + (m : ℝ)) ^ r * A₂ ^ m := by positivity
  have hterm : ∀ p ∈ range (r + 1),
      |(r.choose p : ℝ) * iteratedDeriv p P s * iteratedDeriv (r - p) (fun t : ℝ => t ^ m) s| ≤
        (r.choose p : ℝ) * (2 * 2 ^ p * B p) * ((1 + (m : ℝ)) ^ r * A₂ ^ m) := by
    intro p hp
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hp)
    have hch : (0 : ℝ) ≤ r.choose p := Nat.cast_nonneg _
    by_cases hs : s ∈ Set.Icc (A₁ / 2) A₂
    · have hs0 : 0 ≤ s := by linarith [hs.1]
      have hcut : ∀ A : ℝ, 1 ≤ A →
          |(2 / A) ^ p * iteratedDeriv p detectorCutoff ((2 / A) * s - 1)| ≤ 2 ^ p * B p := by
        intro A hA
        rw [abs_mul, abs_pow]
        have h2A : |2 / A| ≤ 2 := by
          rw [abs_of_pos (by positivity)]
          rw [div_le_iff₀ (by linarith)]; linarith
        have := hB p ((2 / A) * s - 1)
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2A p) this (abs_nonneg _)
          (by positivity)
      have hPb : |iteratedDeriv p P s| ≤ 2 * 2 ^ p * B p := by
        rw [hdP p]
        refine (abs_sub _ _).trans ?_
        have := hcut A₁ h1
        have := hcut A₂ (h1.trans h12)
        linarith
      have hpow : |iteratedDeriv (r - p) (fun t : ℝ => t ^ m) s| ≤ (1 + (m : ℝ)) ^ r * A₂ ^ m := by
        rw [iteratedDeriv_pow, abs_mul, Nat.abs_cast, abs_pow, abs_of_nonneg hs0]
        have hd : ((m.descFactorial (r - p) : ℕ) : ℝ) ≤ (1 + (m : ℝ)) ^ r := by
          calc ((m.descFactorial (r - p) : ℕ) : ℝ) ≤ ((m ^ (r - p) : ℕ) : ℝ) := by
                exact_mod_cast Nat.descFactorial_le_pow m (r - p)
            _ = (m : ℝ) ^ (r - p) := by push_cast; ring
            _ ≤ (1 + (m : ℝ)) ^ (r - p) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
            _ ≤ (1 + (m : ℝ)) ^ r := pow_le_pow_right₀
                (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
                (Nat.sub_le r p)
        have hsA : s ^ (m - (r - p)) ≤ A₂ ^ m := by
          calc s ^ (m - (r - p)) ≤ A₂ ^ (m - (r - p)) := pow_le_pow_left₀ hs0 hs.2 _
            _ ≤ A₂ ^ m := pow_le_pow_right₀ (h1.trans h12) (Nat.sub_le _ _)
        exact mul_le_mul hd hsA (by positivity) (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg hch]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPb hch) hpow (abs_nonneg _)
              (mul_nonneg hch (mul_nonneg (by positivity) (hBpos p).le))
    · have hzero : iteratedDeriv p P s = 0 := by
        rw [hdP p]
        rcases not_and_or.mp hs with hlt | hgt
        · push Not at hlt
          have h1' : (2 / A₁) * s - 1 < 0 := by
            have : (2 / A₁) * s < 1 := by
              rw [div_mul_eq_mul_div, div_lt_one hA₁]; linarith
            linarith
          have h2' : (2 / A₂) * s - 1 < 0 := by
            have : (2 / A₂) * s < 1 := by
              rw [div_mul_eq_mul_div, div_lt_one hA₂]
              by_cases hs0 : 0 ≤ s
              · nlinarith
              · push Not at hs0; linarith
            linarith
          rw [iteratedDeriv_detectorCutoff_of_neg p h1', iteratedDeriv_detectorCutoff_of_neg p h2']
          ring
        · push Not at hgt
          have h2' : 1 < (2 / A₂) * s - 1 := by
            have : 2 < (2 / A₂) * s := by
              rw [div_mul_eq_mul_div, lt_div_iff₀ hA₂]; linarith
            linarith
          have h1' : 1 < (2 / A₁) * s - 1 := by
            have : 2 < (2 / A₁) * s := by
              rw [div_mul_eq_mul_div, lt_div_iff₀ hA₁]; linarith
            linarith
          rw [iteratedDeriv_detectorCutoff_of_one_lt p h1', iteratedDeriv_detectorCutoff_of_one_lt p
              h2']
          split_ifs with hp0
          · subst hp0; ring
          · ring
      rw [hzero, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hch (mul_nonneg (by positivity) (hBpos p).le)) hX0
  rw [hleib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  rw [mul_assoc]

/-- The band kernel has bounded derivatives of every order. -/
lemma monomialBandKernel_hasBoundedDerivs {A₁ A₂ : ℝ} (m : ℕ) (h1 : 1 ≤ A₁) (h12 : A₁ ≤ A₂) :
    HasBoundedDerivs (monomialBandKernel A₁ A₂ m) := by
  refine ⟨monomialBandKernel_contDiff A₁ A₂ m, fun r => ?_⟩
  obtain ⟨K, _, hK⟩ := monomialBandKernel_iteratedDeriv_le r
  exact ⟨K * (1 + (m : ℝ)) ^ r * A₂ ^ m, fun s => hK A₁ A₂ m s h1 h12⟩

/-- One half of the band kernel: `ρ_cut(2s/A - 1) s^m`. -/
noncomputable def bandHalf (A : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  detectorCutoff (2 * s / A - 1) * s ^ m

lemma bandHalf_integrable {κ : ℝ} (hκ : 0 < κ) (A : ℝ) (m : ℕ) (a : ℝ) :
    Integrable (fun x => bandHalf A m (a + Real.log x))
      ((gammaMeasure κ).restrict (Set.Ioi 0)) := by
  have hI := GammaLaw.integrable_one_add_abs_log_pow hκ (-1) m
  have hI' := hI.const_mul ((1 + |a|) ^ m)
  refine hI'.mono ?_ (ae_of_all _ fun x => ?_)
  · exact (((contDiff_detectorCutoff_rescale A).continuous.mul (continuous_pow m)).measurable.comp
      (measurable_const.add Real.measurable_log)).aestronglyMeasurable
  · simp only [bandHalf, neg_neg, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + |a|) ^ m * (1 + |Real.log x|) ^ m)]
    rw [abs_mul, abs_pow]
    have h1 : |detectorCutoff (2 * (a + Real.log x) / A - 1)| ≤ 1 := by
      unfold detectorCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have h2 : |a + Real.log x| ^ m ≤ (1 + |a|) ^ m * (1 + |Real.log x|) ^ m := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith [abs_add_le a (Real.log x), abs_nonneg a, abs_nonneg (Real.log x)]
    calc
      |detectorCutoff (2 * (a + Real.log x) / A - 1)| * |a + Real.log x| ^ m
          ≤ 1 * ((1 + |a|) ^ m * (1 + |Real.log x|) ^ m) :=
            mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = (1 + |a|) ^ m * (1 + |Real.log x|) ^ m := one_mul _

/-- The monomial profile as a gamma integral of `bandHalf` on the positive domain. -/
lemma monomialProfile_eq_integral_bandHalf {κ c cm v t : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hcm : 0 < cm) (hv : 0 < v) (ht : 0 < t) (m : ℕ) :
    monomialProfile κ c cm v m t = (c ^ m)⁻¹ *
      ∫ x, bandHalf (v * cm) m (c - Real.log t + Real.log x)
        ∂((gammaMeasure κ).restrict (Set.Ioi 0)) := by
  unfold monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcm, hv, ht⟩, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx : 0 < x := hx
  have hlog : Real.log (Real.exp c * x / t) = c - Real.log t + Real.log x := by
    rw [Real.log_div (mul_ne_zero (Real.exp_pos c).ne' hx.ne') ht.ne',
      Real.log_mul (Real.exp_pos c).ne' hx.ne', Real.log_exp]
    ring
  simp only [bandHalf, hlog]
  rw [div_pow]
  ring

end AnalyticRankExpDecay
