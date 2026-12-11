module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.Schwarz

import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import Mathlib.Tactic.TypeStar

/-!
# The kernel `∫₀^∞ u^{p-1} (u + a)^{q-1} e^{-bu} du / Γ(p)` and its entire continuation

For `a, b > 0`, `kerIntegral p q a b = ∫₀^∞ u^{p-1} (u + a)^{q-1} e^{-bu} du` converges for
`Re p > 0`, and one integration by parts gives

`p · kerIntegral p q = b · kerIntegral (p+1) q - (q-1) · kerIntegral (p+1) (q-1)`.

Hence `kerG a b c₁ c₂ s = kerIntegral (s+c₁) (s+c₂) a b / Γ(s+c₁)` satisfies
`kerG c₁ c₂ = b · kerG (c₁+1) c₂ - (s + c₂ - 1) · kerG (c₁+1) (c₂-1)`. Iterating the recurrence
`m` times (`kerH`) continues `kerG` to `Re (s + c₁) > -m`, and `kerExt` glues these
continuations into an entire function, continuous in `b`, of order at most `2`, with polynomial
dependence on `a`, `a⁻¹`, `b`, `b⁻¹` on every vertical strip. This is Tricomi's confluent
hypergeometric function `U` in disguise.

## Main results

* `kerIntegral_recurrence`: the integration by parts identity.
* `differentiableAt_integral_of_dominated`: holomorphy of a parametric integral dominated on a
  ball.
* `kerExt_eq_kerG`, `differentiable_kerExt`, `continuousOn_kerExt_b`: `kerExt` continues `kerG`,
  is entire in `s` and continuous in `b`.
* `exists_norm_kerExt_le`: on `|Re s| ≤ T`,
  `‖kerExt a b c₁ c₂ s‖ ≤ K e^{C (1 + |s|)²} (1 + a + a⁻¹)^R (1 + b + b⁻¹)^L`.

## References

* NIST Digital Library of Mathematical Functions, https://dlmf.nist.gov, §13.4 (integral
  representations of `U(a, b, z)`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter

open scoped Topology

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Confluent

/-! ### Real inequalities and integrals -/

theorem one_add_rpow_le {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    (1 + u) ^ M ≤ 2 ^ M * (1 + u ^ M) := by
  rcases le_total u 1 with h | h
  · calc (1 + u) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      _ ≤ 2 ^ M * (1 + u ^ M) := by
        have : 0 ≤ u ^ M := Real.rpow_nonneg hu M
        nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) M]
  · calc (1 + u) ^ M ≤ (2 * u) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      _ = 2 ^ M * u ^ M := Real.mul_rpow (by norm_num) hu
      _ ≤ 2 ^ M * (1 + u ^ M) := by
        have := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) M
        nlinarith

theorem add_rpow_le {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (r : ℝ) :
    (u + a) ^ r ≤ (1 + a + a⁻¹) ^ |r| * (1 + u) ^ |r| := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  have h1 : 1 ≤ (1 + u) ^ |r| := Real.one_le_rpow (by linarith) (abs_nonneg r)
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, ← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) hr
  · rw [abs_of_neg hr]
    calc (u + a) ^ r ≤ a ^ r := Real.rpow_le_rpow_of_nonpos ha (by linarith) hr.le
      _ = (a⁻¹) ^ (-r) := by rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg]
      _ ≤ (1 + a + a⁻¹) ^ (-r) := Real.rpow_le_rpow hai.le (by linarith) (by linarith)
      _ ≤ (1 + a + a⁻¹) ^ (-r) * (1 + u) ^ (-r) := by
        rw [abs_of_neg hr] at h1
        have := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 1 + a + a⁻¹) (-r)
        nlinarith

theorem integrableOn_rpow_mul_exp {γ b : ℝ} (hγ : -1 < γ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ γ * Real.exp (-(b * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hγ one_pos hb
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

theorem integrableOn_rpow_one_add_rpow_mul_exp {γ M b : ℝ} (hγ : -1 < γ) (hM : 0 ≤ M)
    (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ γ * (1 + u) ^ M * Real.exp (-(b * u))) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ => 2 ^ M * (u ^ γ * Real.exp (-(b * u)) +
      u ^ (γ + M) * Real.exp (-(b * u)))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp hγ hb).add
      (integrableOn_rpow_mul_exp (by linarith) hb)).const_mul _
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hu0]
  have h := one_add_rpow_le hM hu0.le
  have h2 : 0 ≤ u ^ γ * Real.exp (-(b * u)) := by positivity
  calc u ^ γ * (1 + u) ^ M * Real.exp (-(b * u))
      = (1 + u) ^ M * (u ^ γ * Real.exp (-(b * u))) := by ring
    _ ≤ (2 ^ M * (1 + u ^ M)) * (u ^ γ * Real.exp (-(b * u))) :=
        mul_le_mul_of_nonneg_right h h2
    _ = _ := by ring

theorem integral_rpow_one_add_rpow_mul_exp_le {P R b : ℝ} (hP : 1 ≤ P) (hR : 0 ≤ R)
    (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u ^ (P - 1) * (1 + u) ^ R * Real.exp (-(b * u)) ≤
      2 ^ (P - 1 + R) * (1 / b + (1 / b) ^ (P + R) * Real.Gamma (P + R)) := by
  set M := P - 1 + R with hMdef
  have hM : 0 ≤ M := by linarith
  have hI1 : IntegrableOn (fun u : ℝ => u ^ ((1 : ℝ) - 1) * Real.exp (-(b * u))) (Ioi 0) :=
    integrableOn_rpow_mul_exp (by norm_num) hb
  have hI2 : IntegrableOn (fun u : ℝ => u ^ ((P + R) - 1) * Real.exp (-(b * u))) (Ioi 0) :=
    integrableOn_rpow_mul_exp (by linarith) hb
  have hv1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hb
  have hv2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := P + R) (by linarith) hb
  have hmono : ∫ u in Ioi (0 : ℝ), u ^ (P - 1) * (1 + u) ^ R * Real.exp (-(b * u)) ≤
      ∫ u in Ioi (0 : ℝ), 2 ^ M * (u ^ ((1 : ℝ) - 1) * Real.exp (-(b * u)) +
        u ^ ((P + R) - 1) * Real.exp (-(b * u))) := by
    refine setIntegral_mono_on ?_ ((hI1.add hI2).const_mul _) measurableSet_Ioi ?_
    · exact integrableOn_rpow_one_add_rpow_mul_exp (by linarith) hR hb
    · intro u hu
      have hu0 : 0 < u := hu
      have h1 : u ^ (P - 1) ≤ (1 + u) ^ (P - 1) :=
        Real.rpow_le_rpow hu0.le (by linarith) (by linarith)
      have h2 : (1 + u) ^ (P - 1) * (1 + u) ^ R = (1 + u) ^ M := by
        rw [← Real.rpow_add (by linarith)]
      have h3 := one_add_rpow_le hM hu0.le
      have he : 0 < Real.exp (-(b * u)) := Real.exp_pos _
      have hPR : (P + R) - 1 = M := by rw [hMdef]; ring
      rw [hPR, sub_self, Real.rpow_zero]
      have hR' : 0 ≤ (1 + u) ^ R := Real.rpow_nonneg (by linarith) R
      calc u ^ (P - 1) * (1 + u) ^ R * Real.exp (-(b * u))
          ≤ (1 + u) ^ (P - 1) * (1 + u) ^ R * Real.exp (-(b * u)) := by gcongr
        _ = (1 + u) ^ M * Real.exp (-(b * u)) := by rw [h2]
        _ ≤ (2 ^ M * (1 + u ^ M)) * Real.exp (-(b * u)) := by gcongr
        _ = _ := by ring
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add hI1 hI2, hv1, hv2, Real.Gamma_one, Real.rpow_one,
    mul_one]

/-! ### The integrand and the integral -/

/-- The integrand `u^{p-1} (u + a)^{q-1} e^{-bu}`. -/
def kerInt (p q : ℂ) (a b u : ℝ) : ℂ :=
  (u : ℂ) ^ (p - 1) * ((u : ℂ) + a) ^ (q - 1) * cexp (-((b : ℂ) * u))

/-- `∫₀^∞ u^{p-1} (u + a)^{q-1} e^{-bu} du`. -/
def kerIntegral (p q : ℂ) (a b : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), kerInt p q a b u

theorem norm_kerInt {p q : ℂ} {a b u : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    ‖kerInt p q a b u‖ = u ^ (p.re - 1) * (u + a) ^ (q.re - 1) * Real.exp (-(b * u)) := by
  have hua : (0 : ℝ) < u + a := by linarith
  have h1 : ((u : ℂ) + a) = ((u + a : ℝ) : ℂ) := by push_cast; ring
  rw [kerInt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, h1,
    norm_cpow_eq_rpow_re_of_pos hua, Complex.norm_exp]
  simp

theorem measurable_kerInt (p q : ℂ) (a b : ℝ) : Measurable (kerInt p q a b) := by
  unfold kerInt; fun_prop

theorem norm_kerInt_le {p q : ℂ} {a b u : ℝ} (hu : 0 < u) (ha : 0 < a) :
    ‖kerInt p q a b u‖ ≤ (1 + a + a⁻¹) ^ |q.re - 1| *
      (u ^ (p.re - 1) * (1 + u) ^ |q.re - 1| * Real.exp (-(b * u))) := by
  rw [norm_kerInt hu ha.le]
  have h := add_rpow_le hu.le ha (q.re - 1)
  have h0 : 0 ≤ u ^ (p.re - 1) * Real.exp (-(b * u)) := by positivity
  calc u ^ (p.re - 1) * (u + a) ^ (q.re - 1) * Real.exp (-(b * u))
      = (u + a) ^ (q.re - 1) * (u ^ (p.re - 1) * Real.exp (-(b * u))) := by ring
    _ ≤ ((1 + a + a⁻¹) ^ |q.re - 1| * (1 + u) ^ |q.re - 1|) *
        (u ^ (p.re - 1) * Real.exp (-(b * u))) := mul_le_mul_of_nonneg_right h h0
    _ = _ := by ring

theorem integrableOn_kerInt {p q : ℂ} {a b : ℝ} (hp : 0 < p.re) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (kerInt p q a b) (Ioi 0) := by
  refine ((integrableOn_rpow_one_add_rpow_mul_exp (γ := p.re - 1) (by linarith)
    (abs_nonneg (q.re - 1)) hb).const_mul ((1 + a + a⁻¹) ^ |q.re - 1|)).mono'
    (measurable_kerInt p q a b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_kerInt_le hu ha

/-! ### Integration by parts -/

theorem kerIntegral_recurrence {p q : ℂ} {a b : ℝ} (hp : 0 < p.re) (ha : 0 < a) (hb : 0 < b) :
    p * kerIntegral p q a b =
      b * kerIntegral (p + 1) q a b - (q - 1) * kerIntegral (p + 1) (q - 1) a b := by
  have hp0 : p ≠ 0 := fun h => by rw [h] at hp; simp at hp
  have hp1 : (p + 1).re > 0 := by simp; linarith
  set u : ℝ → ℂ := fun t => ((t : ℂ) + a) ^ (q - 1) * cexp (-((b : ℂ) * t)) with hu
  set u' : ℝ → ℂ := fun t => (q - 1) * ((t : ℂ) + a) ^ (q - 1 - 1) * cexp (-((b : ℂ) * t)) +
    ((t : ℂ) + a) ^ (q - 1) * (cexp (-((b : ℂ) * t)) * (-(b : ℂ))) with hu'
  set v : ℝ → ℂ := fun t => (t : ℂ) ^ (p - 1 + 1) / (p - 1 + 1) with hv
  set v' : ℝ → ℂ := fun t => (t : ℂ) ^ (p - 1) with hv'
  have hslit : ∀ t : ℝ, 0 ≤ t → ((t : ℂ) + a) ∈ slitPlane := fun t ht => by
    rw [mem_slitPlane_iff]; left; simp; linarith
  have hderu : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (u' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => (w + a) ^ (q - 1)) ((q - 1) * ((t : ℂ) + a) ^ (q - 1 - 1))
        (t : ℂ) := by
      have := ((hasDerivAt_id (t : ℂ)).add_const (a : ℂ)).cpow_const (c := q - 1) (hslit t ht)
      simpa using this
    have h2 : HasDerivAt (fun w : ℂ => cexp (-((b : ℂ) * w))) (cexp (-((b : ℂ) * t)) * (-(b : ℂ)))
        (t : ℂ) := by
      have := ((hasDerivAt_id (t : ℂ)).const_mul (b : ℂ)).neg.cexp
      simpa using this
    exact (h1.mul h2).comp_ofReal
  have hderv : ∀ t : ℝ, 0 < t → HasDerivAt v (v' t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const' ht.ne' (by intro h; apply hp0; linear_combination h)
  have hpv : p - 1 + 1 = p := by ring
  have huv' : u * v' = kerInt p q a b := by
    funext t; simp only [Pi.mul_apply, hu, hv', kerInt]; ring
  have huv : u * v = fun t => p⁻¹ * kerInt (p + 1) q a b t := by
    funext t; simp only [Pi.mul_apply, hu, hv, kerInt, hpv, add_sub_cancel_right]; field_simp
  have hu'v : u' * v = fun t => p⁻¹ * ((q - 1) * kerInt (p + 1) (q - 1) a b t -
      b * kerInt (p + 1) q a b t) := by
    funext t; simp only [Pi.mul_apply, hu', hv, kerInt, hpv, add_sub_cancel_right]
    field_simp; ring
  have iK := integrableOn_kerInt (p := p) (q := q) hp ha hb
  have iK1 := integrableOn_kerInt (p := p + 1) (q := q) hp1 ha hb
  have iK2 := integrableOn_kerInt (p := p + 1) (q := q - 1) hp1 ha hb
  have iuv' : IntegrableOn (u * v') (Ioi 0) := by rw [huv']; exact iK
  have iu'v : IntegrableOn (u' * v) (Ioi 0) := by
    rw [hu'v]; exact ((iK2.const_mul _).sub (iK1.const_mul _)).const_mul _
  have iuv : IntegrableOn (u * v) (Ioi 0) := by rw [huv]; exact iK1.const_mul _
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    rw [huv]
    have hc : ContinuousAt (fun t : ℝ => p⁻¹ * kerInt (p + 1) q a b t) 0 := by
      unfold kerInt
      refine continuousAt_const.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (by fun_prop))
      · exact continuousAt_ofReal_cpow_const 0 _ (Or.inl (by simpa using hp))
      · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (by simpa using hslit 0 le_rfl)
    have h0 : p⁻¹ * kerInt (p + 1) q a b 0 = 0 := by
      simp only [kerInt, add_sub_cancel_right, ofReal_zero, zero_cpow hp0, zero_mul, mul_zero]
    rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (f' := fun t => u' t * v t + u t * v' t) (fun t ht => ?_) ?_ iuv
    · exact (hderu t (le_of_lt ht)).mul (hderv t ht)
    · exact iu'v.add iuv'
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (v := v) (u' := u')
    (v' := v') (fun t ht => hderu t (le_of_lt ht)) hderv iuv' iu'v hzero hinf
  have hL : ∫ t in Ioi (0 : ℝ), u t * v' t = kerIntegral p q a b := by
    rw [kerIntegral]; congr 1
  have hR : ∫ t in Ioi (0 : ℝ), u' t * v t = p⁻¹ * ((q - 1) * kerIntegral (p + 1) (q - 1) a b -
      b * kerIntegral (p + 1) q a b) := by
    rw [kerIntegral, kerIntegral, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iK2.const_mul _) (iK1.const_mul _), ← integral_const_mul]
    congr 1
  rw [hL, hR] at key
  rw [key]; field_simp; ring

/-! ### Holomorphy and continuity of the kernel integral -/

/-- Differentiation under the integral sign for a pointwise entire family dominated on a ball. -/
theorem differentiableAt_integral_of_dominated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℂ → X → ℂ) (hmeas : ∀ s, Measurable (F s))
    (hhol : ∀ x, Differentiable ℂ (fun s => F s x)) (s₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (bound : X → ℝ) (hbi : Integrable bound μ)
    (hb : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (2 * r), ‖F s x‖ ≤ bound x) :
    DifferentiableAt ℂ (fun s => ∫ x, F s x ∂μ) s₀ := by
  let step : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1)
  have hstep : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun k => one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero k))⟩
  have hdmeas : Measurable (fun x => deriv (fun s => F s x) s₀) := by
    apply measurable_of_tendsto_metrizable
      (f := fun k x => (step k)⁻¹ * (F (s₀ + step k) x - F s₀ x))
      (fun k => measurable_const.mul ((hmeas _).sub (hmeas _)))
    apply tendsto_pi_nhds.mpr
    intro x
    exact ((hhol x s₀).hasDerivAt.tendsto_slope_zero).comp hstep
  have hint0 : Integrable (F s₀) μ :=
    hbi.mono' (hmeas s₀).aestronglyMeasurable
      (hb.mono fun x hx => hx s₀ (Metric.mem_ball_self (by linarith)))
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun s x => deriv (fun s => F s x) s) (x₀ := s₀)
    (s := Metric.ball s₀ r) (bound := fun x => 2 * bound x / r)
    (Metric.ball_mem_nhds s₀ hr)
    (Eventually.of_forall (fun s => (hmeas s).aestronglyMeasurable)) hint0
    hdmeas.aestronglyMeasurable ?_ ((hbi.const_mul 2).div_const r)
    (Eventually.of_forall (fun x s _ => (hhol x s).hasDerivAt))
  · exact result.2.differentiableAt
  · filter_upwards [hb] with x hx
    intro s hs
    have hsub : Metric.ball s r ⊆ Metric.ball s₀ (2 * r) := by
      intro w hw
      have := dist_triangle w s s₀
      rw [Metric.mem_ball] at hw hs ⊢
      linarith
    have hmaps : MapsTo (fun s => F s x) (Metric.ball s r)
        (Metric.closedBall ((fun s => F s x) s) (2 * bound x)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := hx w (hsub hw)
      have h2 := hx s (hsub (Metric.mem_ball_self hr))
      exact (norm_sub_le _ _).trans (by linarith)
    exact Complex.norm_deriv_le_div_of_mapsTo_ball (hhol x).differentiableOn hmaps hr

/-- The entire-in-`s` form of the integrand. -/
def kerIntExp (c₁ c₂ : ℂ) (a b : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  cexp ((s + c₁ - 1) * (Real.log u : ℂ)) * cexp ((s + c₂ - 1) * (Real.log (u + a) : ℂ)) *
    cexp (-((b : ℂ) * u))

theorem kerIntExp_eq {c₁ c₂ : ℂ} {a b u : ℝ} (s : ℂ) (hu : 0 < u) (ha : 0 ≤ a) :
    kerIntExp c₁ c₂ a b s u = kerInt (s + c₁) (s + c₂) a b u := by
  have hua : (0 : ℝ) < u + a := by linarith
  have h1 : ((u : ℂ) + a) = ((u + a : ℝ) : ℂ) := by push_cast; ring
  rw [kerIntExp, kerInt, h1, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hua.ne'), ← ofReal_log hu.le, ← ofReal_log hua.le]
  ring_nf

theorem differentiableAt_kerIntegral {c₁ c₂ : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s₀ : ℂ}
    (hs₀ : 0 < (s₀ + c₁).re) :
    DifferentiableAt ℂ (fun s => kerIntegral (s + c₁) (s + c₂) a b) s₀ := by
  set P₀ := (s₀ + c₁).re
  set r := P₀ / 4 with hr
  have hr0 : 0 < r := by positivity
  set R := |(s₀ + c₂).re - 1| + 2 * r
  have hR : 0 ≤ R := by positivity
  have heq : (fun s => kerIntegral (s + c₁) (s + c₂) a b) =
      fun s => ∫ u, kerIntExp c₁ c₂ a b s u ∂(volume.restrict (Ioi 0)) := by
    funext s
    rw [kerIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    exact (kerIntExp_eq s hu ha.le).symm
  rw [heq]
  refine differentiableAt_integral_of_dominated _ (kerIntExp c₁ c₂ a b)
    (fun s => by unfold kerIntExp; fun_prop) (fun u => by unfold kerIntExp; fun_prop) s₀ hr0
    (fun u => (1 + a + a⁻¹) ^ R * ((u ^ (P₀ / 2 - 1) + u ^ (3 * P₀ / 2 - 1)) * (1 + u) ^ R *
      Real.exp (-(b * u)))) ?_ ?_
  · have h1 := integrableOn_rpow_one_add_rpow_mul_exp (γ := P₀ / 2 - 1) (by linarith) hR hb
    have h2 := integrableOn_rpow_one_add_rpow_mul_exp (γ := 3 * P₀ / 2 - 1) (by linarith) hR hb
    refine IntegrableOn.congr_fun ((h1.add h2).const_mul ((1 + a + a⁻¹) ^ R))
      (fun u _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s hs
    have hu0 : 0 < u := hu
    rw [kerIntExp_eq s hu0 ha.le, norm_kerInt hu0 ha.le]
    have hds : |s.re - s₀.re| < 2 * r := by
      have := Complex.abs_re_le_norm (s - s₀)
      rw [Metric.mem_ball, dist_eq_norm] at hs
      simp only [sub_re] at this
      linarith
    have hsre : (s + c₁).re = s.re + c₁.re := by simp
    have hs0re : P₀ = s₀.re + c₁.re := by simp [P₀]
    have hA : u ^ ((s + c₁).re - 1) ≤ u ^ (P₀ / 2 - 1) + u ^ (3 * P₀ / 2 - 1) := by
      refine rpow_le_rpow_add_rpow_of_mem_Icc hu0 ?_ ?_ <;> rw [hsre] <;>
        [linarith [abs_lt.mp hds]; linarith [abs_lt.mp hds]]
    have hB0 := add_rpow_le hu0.le ha ((s + c₂).re - 1)
    have hRs : |(s + c₂).re - 1| ≤ R := by
      have : (s + c₂).re - 1 = ((s₀ + c₂).re - 1) + (s.re - s₀.re) := by simp; ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith [hds])
    have hB : (u + a) ^ ((s + c₂).re - 1) ≤ (1 + a + a⁻¹) ^ R * (1 + u) ^ R := by
      refine hB0.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr ha]) hRs
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith) hRs
    have he := Real.exp_pos (-(b * u))
    have hA0 : 0 ≤ u ^ ((s + c₁).re - 1) := Real.rpow_nonneg hu0.le _
    calc u ^ ((s + c₁).re - 1) * (u + a) ^ ((s + c₂).re - 1) * Real.exp (-(b * u))
        ≤ (u ^ (P₀ / 2 - 1) + u ^ (3 * P₀ / 2 - 1)) * ((1 + a + a⁻¹) ^ R * (1 + u) ^ R) *
          Real.exp (-(b * u)) := by gcongr
      _ = _ := by ring

theorem continuousAt_kerIntegral_b {p q : ℂ} {a b₀ : ℝ} (hp : 0 < p.re) (ha : 0 < a)
    (hb₀ : 0 < b₀) : ContinuousAt (fun b => kerIntegral p q a b) b₀ := by
  unfold kerIntegral
  refine continuousAt_of_dominated (bound := fun u => ‖kerInt p q a (b₀ / 2) u‖)
    (Eventually.of_forall (fun b => (measurable_kerInt p q a b).aestronglyMeasurable)) ?_
    (integrableOn_kerInt hp ha (by linarith)).norm ?_
  · filter_upwards [lt_mem_nhds (by linarith : b₀ / 2 < b₀)] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [norm_kerInt hu0 ha.le, norm_kerInt hu0 ha.le]
    gcongr
  · exact Eventually.of_forall (fun u => by unfold kerInt; fun_prop)

/-- A bound for `kerIntegral p q a b` uniform over `1 ≤ Re p ≤ P₁`, `|Re q - 1| ≤ R`. -/
theorem norm_kerIntegral_le_unif {p q : ℂ} {a b P₁ R : ℝ} (hp : 1 ≤ p.re) (hpP : p.re ≤ P₁)
    (hq : |q.re - 1| ≤ R) (ha : 0 < a) (hb : 0 < b) :
    ‖kerIntegral p q a b‖ ≤ (1 + a + a⁻¹) ^ R *
      (2 ^ (1 - 1 + (P₁ - 1 + R)) * (1 / b + (1 / b) ^ (1 + (P₁ - 1 + R)) *
        Real.Gamma (1 + (P₁ - 1 + R)))) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hq
  have hint := integrableOn_rpow_one_add_rpow_mul_exp (γ := (1 : ℝ) - 1) (M := P₁ - 1 + R)
    (by norm_num) (by linarith) hb
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖kerInt p q a b u‖ ≤ (1 + a + a⁻¹) ^ R *
      (u ^ ((1 : ℝ) - 1) * (1 + u) ^ (P₁ - 1 + R) * Real.exp (-(b * u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [norm_kerInt hu0 ha.le, sub_self, Real.rpow_zero, one_mul]
    have h1 : u ^ (p.re - 1) ≤ (1 + u) ^ (P₁ - 1) :=
      (Real.rpow_le_rpow hu0.le (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hB0 := add_rpow_le hu0.le ha (q.re - 1)
    have hB : (u + a) ^ (q.re - 1) ≤ (1 + a + a⁻¹) ^ R * (1 + u) ^ R := by
      refine hB0.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr ha]) hq
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith) hq
    have he := Real.exp_pos (-(b * u))
    calc u ^ (p.re - 1) * (u + a) ^ (q.re - 1) * Real.exp (-(b * u))
        ≤ (1 + u) ^ (P₁ - 1) * ((1 + a + a⁻¹) ^ R * (1 + u) ^ R) * Real.exp (-(b * u)) := by
          gcongr
      _ = (1 + a + a⁻¹) ^ R * ((1 + u) ^ (P₁ - 1) * (1 + u) ^ R * Real.exp (-(b * u))) := by ring
      _ = _ := by rw [← Real.rpow_add (by linarith)]
  calc ‖kerIntegral p q a b‖ ≤ ∫ u in Ioi (0 : ℝ), ‖kerInt p q a b u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), (1 + a + a⁻¹) ^ R *
        (u ^ ((1 : ℝ) - 1) * (1 + u) ^ (P₁ - 1 + R) * Real.exp (-(b * u))) :=
        setIntegral_mono_on (integrableOn_kerInt (by linarith) ha hb).norm
          (hint.const_mul _) measurableSet_Ioi hpt
    _ = (1 + a + a⁻¹) ^ R * ∫ u in Ioi (0 : ℝ),
        u ^ ((1 : ℝ) - 1) * (1 + u) ^ (P₁ - 1 + R) * Real.exp (-(b * u)) :=
        integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_rpow_one_add_rpow_mul_exp_le le_rfl (by linarith) hb) (by positivity)

/-! ### The recurrence and the continuation -/

/-- `kerG a b c₁ c₂ s = Γ(s + c₁)⁻¹ ∫₀^∞ u^{s+c₁-1} (u + a)^{s+c₂-1} e^{-bu} du`. -/
def kerG (a b : ℝ) (c₁ c₂ s : ℂ) : ℂ :=
  (Gamma (s + c₁))⁻¹ * kerIntegral (s + c₁) (s + c₂) a b

theorem kerG_recurrence {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c₁ c₂ s : ℂ}
    (hs : 0 < (s + c₁).re) :
    kerG a b c₁ c₂ s =
      b * kerG a b (c₁ + 1) c₂ s - (s + c₂ - 1) * kerG a b (c₁ + 1) (c₂ - 1) s := by
  have hp0 : s + c₁ ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hrec := kerIntegral_recurrence (q := s + c₂) hs ha hb
  have e1 : s + (c₁ + 1) = s + c₁ + 1 := by ring
  have e2 : s + (c₂ - 1) = s + c₂ - 1 := by ring
  have hΓ : Gamma (s + c₁ + 1) = (s + c₁) * Gamma (s + c₁) := Gamma_add_one _ hp0
  have hΓ0 : Gamma (s + c₁) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  simp only [kerG, e1, e2, hΓ]
  rw [mul_inv]
  have : b * ((s + c₁)⁻¹ * (Gamma (s + c₁))⁻¹ * kerIntegral (s + c₁ + 1) (s + c₂) a b) -
      (s + c₂ - 1) * ((s + c₁)⁻¹ * (Gamma (s + c₁))⁻¹ *
        kerIntegral (s + c₁ + 1) (s + c₂ - 1) a b) =
      (Gamma (s + c₁))⁻¹ * (s + c₁)⁻¹ * (b * kerIntegral (s + c₁ + 1) (s + c₂) a b -
        (s + c₂ - 1) * kerIntegral (s + c₁ + 1) (s + c₂ - 1) a b) := by ring
  rw [this, ← hrec]
  field_simp

/-- `m` steps of the recurrence: a continuation of `kerG` to `Re (s + c₁) > -m`. -/
def kerH (a b : ℝ) : ℕ → ℂ → ℂ → ℂ → ℂ
  | 0, c₁, c₂, s => kerG a b c₁ c₂ s
  | m + 1, c₁, c₂, s =>
      b * kerH a b m (c₁ + 1) c₂ s - (s + c₂ - 1) * kerH a b m (c₁ + 1) (c₂ - 1) s

theorem kerH_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∀ c₁ c₂ s : ℂ, -(m : ℝ) < (s + c₁).re → kerH a b (m + 1) c₁ c₂ s = kerH a b m c₁ c₂ s := by
  induction m with
  | zero =>
    intro c₁ c₂ s hs
    simp only [Nat.cast_zero, neg_zero] at hs
    simp only [kerH]
    exact (kerG_recurrence ha hb hs).symm
  | succ m ih =>
    intro c₁ c₂ s hs
    have hs' : -(m : ℝ) < (s + (c₁ + 1)).re := by
      have : (s + (c₁ + 1)).re = (s + c₁).re + 1 := by simp; ring
      push_cast at hs; rw [this]; linarith
    rw [kerH, ih (c₁ + 1) c₂ s hs', ih (c₁ + 1) (c₂ - 1) s hs', kerH]

theorem kerH_eq_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m m' : ℕ} (hmm : m ≤ m')
    {c₁ c₂ s : ℂ} (hs : -(m : ℝ) < (s + c₁).re) : kerH a b m' c₁ c₂ s = kerH a b m c₁ c₂ s := by
  induction m', hmm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [kerH_succ ha hb k c₁ c₂ s (lt_of_le_of_lt (by simp [hk]) hs), ih]

/-- The continuation index used by `kerExt`. -/
def kerIdx (c₁ s : ℂ) : ℕ := ⌈‖s‖ + ‖c₁‖⌉₊ + 1

theorem neg_kerIdx_lt (c₁ s : ℂ) : -(kerIdx c₁ s : ℝ) < (s + c₁).re := by
  have h1 : -‖s + c₁‖ ≤ (s + c₁).re := by
    have := Complex.abs_re_le_norm (s + c₁); linarith [neg_abs_le (s + c₁).re]
  have h2 : ‖s + c₁‖ ≤ ‖s‖ + ‖c₁‖ := norm_add_le _ _
  have h3 : ‖s‖ + ‖c₁‖ ≤ ⌈‖s‖ + ‖c₁‖⌉₊ := Nat.le_ceil _
  simp only [kerIdx]; push_cast; linarith

/-- The entire continuation of `s ↦ kerG a b c₁ c₂ s`. -/
def kerExt (a b : ℝ) (c₁ c₂ s : ℂ) : ℂ := kerH a b (kerIdx c₁ s) c₁ c₂ s

theorem kerExt_eq_kerH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} {c₁ c₂ s : ℂ}
    (hs : -(m : ℝ) < (s + c₁).re) : kerExt a b c₁ c₂ s = kerH a b m c₁ c₂ s := by
  rw [kerExt, ← kerH_eq_of_le ha hb (le_max_left (kerIdx c₁ s) m) (neg_kerIdx_lt c₁ s),
    kerH_eq_of_le ha hb (le_max_right (kerIdx c₁ s) m) hs]

theorem kerExt_eq_kerG {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c₁ c₂ s : ℂ}
    (hs : 0 < (s + c₁).re) : kerExt a b c₁ c₂ s = kerG a b c₁ c₂ s := by
  rw [kerExt_eq_kerH ha hb (m := 0) (by simpa using hs), kerH]

theorem differentiableAt_kerG {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c₁ c₂ s₀ : ℂ}
    (hs : 0 < (s₀ + c₁).re) : DifferentiableAt ℂ (fun s => kerG a b c₁ c₂ s) s₀ := by
  unfold kerG
  refine DifferentiableAt.mul ?_ (differentiableAt_kerIntegral ha hb hs)
  exact (differentiable_one_div_Gamma.comp (differentiable_id.add_const c₁)) s₀

theorem differentiableAt_kerH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∀ c₁ c₂ s₀ : ℂ, -(m : ℝ) < (s₀ + c₁).re →
      DifferentiableAt ℂ (fun s => kerH a b m c₁ c₂ s) s₀ := by
  induction m with
  | zero =>
    intro c₁ c₂ s₀ hs
    simp only [Nat.cast_zero, neg_zero] at hs
    simp only [kerH]
    exact differentiableAt_kerG ha hb hs
  | succ m ih =>
    intro c₁ c₂ s₀ hs
    have hs' : -(m : ℝ) < (s₀ + (c₁ + 1)).re := by
      have : (s₀ + (c₁ + 1)).re = (s₀ + c₁).re + 1 := by simp; ring
      push_cast at hs; rw [this]; linarith
    simp only [kerH]
    exact ((ih _ _ _ hs').const_mul _).sub
      (((differentiableAt_id.add_const _).sub_const _).mul (ih _ _ _ hs'))

theorem differentiable_kerExt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c₁ c₂ : ℂ) :
    Differentiable ℂ (kerExt a b c₁ c₂) := by
  intro s₀
  set m := kerIdx c₁ s₀
  have hU : {s : ℂ | -(m : ℝ) < (s + c₁).re} ∈ 𝓝 s₀ :=
    (isOpen_lt continuous_const (continuous_re.comp (continuous_id.add continuous_const))).mem_nhds
      (neg_kerIdx_lt c₁ s₀)
  refine (differentiableAt_kerH ha hb m c₁ c₂ s₀ (neg_kerIdx_lt c₁ s₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with s hs
  exact kerExt_eq_kerH ha hb hs

theorem continuousOn_kerH_b {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∀ c₁ c₂ s : ℂ, -(m : ℝ) < (s + c₁).re →
      ContinuousOn (fun b => kerH a b m c₁ c₂ s) (Ioi 0) := by
  induction m with
  | zero =>
    intro c₁ c₂ s hs
    simp only [Nat.cast_zero, neg_zero] at hs
    simp only [kerH, kerG]
    intro b hb
    exact (continuousAt_const.mul (continuousAt_kerIntegral_b hs ha hb)).continuousWithinAt
  | succ m ih =>
    intro c₁ c₂ s hs
    have hs' : -(m : ℝ) < (s + (c₁ + 1)).re := by
      have : (s + (c₁ + 1)).re = (s + c₁).re + 1 := by simp; ring
      push_cast at hs; rw [this]; linarith
    simp only [kerH]
    exact ((continuous_ofReal.continuousOn).mul (ih _ _ _ hs')).sub
      (continuousOn_const.mul (ih _ _ _ hs'))

theorem continuousOn_kerExt_b {a : ℝ} (ha : 0 < a) (c₁ c₂ s : ℂ) :
    ContinuousOn (fun b => kerExt a b c₁ c₂ s) (Ioi 0) :=
  continuousOn_kerH_b ha _ c₁ c₂ s (neg_kerIdx_lt c₁ s)

/-! ### Bounds -/

theorem norm_kerH_le {a b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    ∀ (c₁ c₂ s : ℂ) (M : ℝ), 0 ≤ M →
      (∀ j : ℕ, j ≤ m → ‖kerG a b (c₁ + m) (c₂ - j) s‖ ≤ M) →
      ‖kerH a b m c₁ c₂ s‖ ≤ (b + ‖s + c₂‖ + m) ^ m * M := by
  induction m with
  | zero =>
    intro c₁ c₂ s M _ h
    simpa [kerH] using h 0 le_rfl
  | succ m ih =>
    intro c₁ c₂ s M hM h
    have hX := ih (c₁ + 1) c₂ s M hM (fun j hj => by
      have := h j (by omega)
      have e : c₁ + 1 + (m : ℂ) = c₁ + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rwa [e])
    have hY := ih (c₁ + 1) (c₂ - 1) s M hM (fun j hj => by
      have := h (j + 1) (by omega)
      have e : c₁ + 1 + (m : ℂ) = c₁ + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      have e2 : c₂ - 1 - (j : ℂ) = c₂ - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rwa [e, e2])
    set Z := b + ‖s + c₂‖ + ((m + 1 : ℕ) : ℝ) with hZ
    have hn1 : ‖s + (c₂ - 1)‖ ≤ ‖s + c₂‖ + 1 := by
      have : s + (c₂ - 1) = (s + c₂) - 1 := by ring
      rw [this]; exact (norm_sub_le _ _).trans (by simp)
    have hn2 : ‖s + c₂ - 1‖ ≤ ‖s + c₂‖ + 1 := (norm_sub_le _ _).trans (by simp)
    have hZ0 : 0 ≤ b + ‖s + c₂‖ + m := by positivity
    have hX' : ‖kerH a b m (c₁ + 1) c₂ s‖ ≤ Z ^ m * M :=
      hX.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hZ0 (by rw [hZ]; push_cast; linarith) m) hM)
    have hY' : ‖kerH a b m (c₁ + 1) (c₂ - 1) s‖ ≤ Z ^ m * M :=
      hY.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by rw [hZ]; push_cast; linarith) m) hM)
    have hZm : 0 ≤ Z ^ m * M := by positivity
    rw [kerH]
    calc ‖(b : ℂ) * kerH a b m (c₁ + 1) c₂ s - (s + c₂ - 1) * kerH a b m (c₁ + 1) (c₂ - 1) s‖
        ≤ b * ‖kerH a b m (c₁ + 1) c₂ s‖ + ‖s + c₂ - 1‖ * ‖kerH a b m (c₁ + 1) (c₂ - 1) s‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
      _ ≤ b * (Z ^ m * M) + (‖s + c₂‖ + 1) * (Z ^ m * M) := by gcongr
      _ = (b + ‖s + c₂‖ + 1) * (Z ^ m * M) := by ring
      _ ≤ Z * (Z ^ m * M) := by
          gcongr; rw [hZ]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      _ = Z ^ (m + 1) * M := by ring

theorem norm_inv_Gamma_le_exp_sq (w : ℂ) : ‖(Gamma w)⁻¹‖ ≤ Real.exp (22 * (1 + ‖w‖) ^ 2) := by
  refine (Complex.norm_inv_Gamma_le_exp_mul_log w).trans (Real.exp_le_exp.mpr ?_)
  have h1 : Real.log (2 + ‖w‖) ≤ 1 + ‖w‖ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 + ‖w‖); linarith
  have h2 : 0 ≤ 22 * (1 + ‖w‖) := by positivity
  calc 22 * (1 + ‖w‖) * Real.log (2 + ‖w‖) ≤ 22 * (1 + ‖w‖) * (1 + ‖w‖) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = 22 * (1 + ‖w‖) ^ 2 := by ring

theorem norm_inv_Gamma_le_of_norm_le {p : ℂ} {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hp : ‖p‖ ≤ x + D) : ‖(Gamma p)⁻¹‖ ≤ Real.exp (22 * (1 + D) ^ 2 * (1 + x) ^ 2) := by
  refine (norm_inv_Gamma_le_exp_sq p).trans (Real.exp_le_exp.mpr ?_)
  have h1 : 1 + ‖p‖ ≤ (1 + D) * (1 + x) := by nlinarith [mul_nonneg hD hx]
  have h2 : (1 + ‖p‖) ^ 2 ≤ ((1 + D) * (1 + x)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow] at h2
  linarith

theorem inner_le {b E c : ℝ} (hb : 0 < b) (hE : 1 ≤ E) (hc : 0 ≤ c) :
    c * (1 / b + (1 / b) ^ E * Real.Gamma E) ≤
      (c * (1 + Real.Gamma E)) * (1 + b + b⁻¹) ^ E := by
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hB'1 : 1 ≤ 1 + b + b⁻¹ := by linarith
  have h1b : 1 / b ≤ 1 + b + b⁻¹ := by rw [one_div]; linarith
  have h1 : 1 / b ≤ (1 + b + b⁻¹) ^ E :=
    h1b.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hB'1 hE)
  have h2 : (1 / b) ^ E ≤ (1 + b + b⁻¹) ^ E := Real.rpow_le_rpow (by positivity) h1b (by linarith)
  have hΓE : 0 < Real.Gamma E := Real.Gamma_pos_of_pos (by linarith)
  have : 1 / b + (1 / b) ^ E * Real.Gamma E ≤ (1 + b + b⁻¹) ^ E * (1 + Real.Gamma E) := by
    have := mul_le_mul_of_nonneg_right h2 hΓE.le
    linarith
  calc c * (1 / b + (1 / b) ^ E * Real.Gamma E) ≤ c * ((1 + b + b⁻¹) ^ E * (1 + Real.Gamma E)) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

theorem poly_le {b x y m : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) {z : ℝ}
    (hz : z ≤ x + y) :
    b + z + m ≤ (1 + b + b⁻¹) * ((1 + y + m) * (1 + x)) := by
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have h1 : b + z + m ≤ (1 + b) * (1 + y + m + x) := by nlinarith
  have hym : 0 ≤ y + m := by linarith
  have h2 : 1 + y + m + x ≤ (1 + y + m) * (1 + x) := by nlinarith [mul_nonneg hym hx]
  calc b + z + m ≤ (1 + b) * (1 + y + m + x) := h1
    _ ≤ (1 + b + b⁻¹) * ((1 + y + m) * (1 + x)) :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)

theorem one_add_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ Real.exp (m * (1 + x) ^ 2) := by
  calc (1 + x) ^ m ≤ Real.exp x ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) m
    _ = Real.exp (m * x) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg m))

theorem norm_kerG_le {a b P₁ R D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    {c₁ c₂ s : ℂ} (hp1 : 1 ≤ (s + c₁).re) (hpP : (s + c₁).re ≤ P₁)
    (hqR : |(s + c₂).re - 1| ≤ R) (hpn : ‖s + c₁‖ ≤ ‖s‖ + D) :
    ‖kerG a b c₁ c₂ s‖ ≤ Real.exp (22 * (1 + D) ^ 2 * (1 + ‖s‖) ^ 2) *
      ((1 + a + a⁻¹) ^ R * ((2 ^ (1 - 1 + (P₁ - 1 + R)) * (1 + Real.Gamma (1 + (P₁ - 1 + R)))) *
        (1 + b + b⁻¹) ^ (1 + (P₁ - 1 + R)))) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hqR
  rw [kerG, norm_mul]
  have hK := norm_kerIntegral_le_unif hp1 hpP hqR ha hb
  have hΓ := norm_inv_Gamma_le_of_norm_le (norm_nonneg s) hD hpn
  have hE : 1 ≤ 1 + (P₁ - 1 + R) := by linarith
  have hin := inner_le hb hE (by positivity : (0:ℝ) ≤ 2 ^ (1 - 1 + (P₁ - 1 + R)))
  refine mul_le_mul hΓ (hK.trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left hin (by positivity)

/-- **The strip bound**: on `|Re s| ≤ T`, `kerExt` is bounded by
`K e^{C (1 + |s|)^2} (1 + a + a⁻¹)^R (1 + b + b⁻¹)^L`. -/
theorem exists_norm_kerExt_le (c₁ c₂ : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K C R L : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ R ∧ 0 ≤ L ∧
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ s : ℂ, |s.re| ≤ T →
        ‖kerExt a b c₁ c₂ s‖ ≤
          K * Real.exp (C * (1 + ‖s‖) ^ 2) * (1 + a + a⁻¹) ^ R * (1 + b + b⁻¹) ^ L := by
  set m : ℕ := ⌈T + ‖c₁‖⌉₊ + 1 with hm
  have hm1 : T + ‖c₁‖ + 1 ≤ (m : ℝ) := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (T + ‖c₁‖)]
  set D : ℝ := ‖c₁‖ + m
  have hD : 0 ≤ D := by positivity
  set P₁ : ℝ := T + D
  set R : ℝ := T + ‖c₂‖ + m + 1
  have hR : 0 ≤ R := by positivity
  set E : ℝ := 1 + (P₁ - 1 + R)
  have hE : 1 ≤ E := by simp only [E, P₁, D]; linarith [norm_nonneg c₁]
  set G₀ : ℝ := 2 ^ (1 - 1 + (P₁ - 1 + R)) * (1 + Real.Gamma E)
  have hG₀ : 0 ≤ G₀ := by
    have : 0 < Real.Gamma E := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨G₀ * (1 + ‖c₂‖ + m) ^ m, 22 * (1 + D) ^ 2 + m, R, E + m, by positivity,
    by positivity, hR, by positivity, ?_⟩
  intro a b ha hb s hs
  set B' : ℝ := 1 + b + b⁻¹
  have hB'1 : 1 ≤ B' := by simp only [B']; linarith [inv_pos.mpr hb]
  have hsre := abs_le.mp hs
  have hc₁ := abs_le.mp (Complex.abs_re_le_norm c₁)
  have hc₂ := abs_le.mp (Complex.abs_re_le_norm c₂)
  have hsm : -(m : ℝ) < (s + c₁).re := by simp only [add_re]; linarith
  rw [kerExt_eq_kerH ha hb hsm]
  set M : ℝ := Real.exp (22 * (1 + D) ^ 2 * (1 + ‖s‖) ^ 2) * ((1 + a + a⁻¹) ^ R * (G₀ * B' ^ E))
    with hMdef
  have hM : 0 ≤ M := by positivity
  have hbase : ∀ j : ℕ, j ≤ m → ‖kerG a b (c₁ + m) (c₂ - j) s‖ ≤ M := by
    intro j hj
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have e1 : s + (c₁ + (m : ℂ)) = s + c₁ + m := by ring
    have hpre : (s + (c₁ + (m : ℂ))).re = s.re + c₁.re + m := by simp; ring
    have hqre : (s + (c₂ - (j : ℂ))).re = s.re + c₂.re - j := by simp; ring
    have hp1 : 1 ≤ (s + (c₁ + (m : ℂ))).re := by rw [hpre]; linarith
    have hpP : (s + (c₁ + (m : ℂ))).re ≤ P₁ := by rw [hpre]; simp only [P₁, D]; linarith
    have hqR : |(s + (c₂ - (j : ℂ))).re - 1| ≤ R := by
      rw [hqre, abs_le]; constructor <;> simp only [R] <;> linarith
    have hpn : ‖s + (c₁ + (m : ℂ))‖ ≤ ‖s‖ + D := by
      have h1 := norm_add_le s (c₁ + (m : ℂ))
      have h2 := norm_add_le c₁ (m : ℂ)
      rw [Complex.norm_natCast] at h2
      simp only [D]; linarith
    exact norm_kerG_le ha hb hD hp1 hpP hqR hpn
  have hH := norm_kerH_le hb.le m c₁ c₂ s M hM hbase
  refine hH.trans ?_
  have hpoly : (b + ‖s + c₂‖ + m) ^ m ≤ B' ^ (m : ℝ) * ((1 + ‖c₂‖ + m) ^ m *
      Real.exp (m * (1 + ‖s‖) ^ 2)) := by
    have h1 := poly_le hb (norm_nonneg s) (norm_nonneg c₂) (Nat.cast_nonneg m) (norm_add_le s c₂)
    have h2 := one_add_pow_le_exp ‖s‖ (norm_nonneg s) m
    calc (b + ‖s + c₂‖ + m) ^ m ≤ (B' * ((1 + ‖c₂‖ + m) * (1 + ‖s‖))) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
      _ = B' ^ m * ((1 + ‖c₂‖ + m) ^ m * (1 + ‖s‖) ^ m) := by rw [mul_pow, mul_pow]
      _ ≤ B' ^ (m : ℝ) * ((1 + ‖c₂‖ + m) ^ m * Real.exp (m * (1 + ‖s‖) ^ 2)) := by
          rw [Real.rpow_natCast]; gcongr
  have hBE : B' ^ (m : ℝ) * B' ^ E = B' ^ (E + m) := by
    rw [← Real.rpow_add (by linarith), add_comm]
  have hexp : Real.exp (m * (1 + ‖s‖) ^ 2) * Real.exp (22 * (1 + D) ^ 2 * (1 + ‖s‖) ^ 2) =
      Real.exp ((22 * (1 + D) ^ 2 + m) * (1 + ‖s‖) ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (b + ‖s + c₂‖ + m) ^ m * M
      ≤ (B' ^ (m : ℝ) * ((1 + ‖c₂‖ + m) ^ m * Real.exp (m * (1 + ‖s‖) ^ 2))) * M :=
        mul_le_mul_of_nonneg_right hpoly hM
    _ = G₀ * (1 + ‖c₂‖ + m) ^ m * (Real.exp (m * (1 + ‖s‖) ^ 2) *
          Real.exp (22 * (1 + D) ^ 2 * (1 + ‖s‖) ^ 2)) *
          (1 + a + a⁻¹) ^ R * (B' ^ (m : ℝ) * B' ^ E) := by rw [hMdef]; ring
    _ = _ := by rw [hexp, hBE]


end AnalyticRankExpDecay.Shimura.Confluent

end

end
