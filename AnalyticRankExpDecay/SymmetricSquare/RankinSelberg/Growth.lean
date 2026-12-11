module

public import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.EulerProduct

import PrimeNumberTheoremAnd.StrongPNT

import AnalyticRankExpDecay.NumberTheory.Zeta.RightOfOne

/-!
# `H(s) = (s - 1) ζ(s) L(s, sym² g)`: entire, reflection, growth

For a parameter system `Φ` with `SymSquareBase Φ` and `F = rankinOf Φ g = ζ · L(·, sym² g)`, this
file collects the analytic facts about `F` and `H(s) = (s - 1) F(s)` needed by the local partial
fractions:

* `F(s̄) = conj F(s)`, from the real local polynomials, the identity theorem and
  `riemannZeta_conj`;
* `H = poleRemovedExt Φ g`, the function `(s - 1) F(s)` with its removable singularity at `1` filled
  in by the residue, is entire and `H(1) ≠ 0`; in particular `F(1) ≠ 0`;
* `‖H(z)‖ ≤ C (2 + |T|)³` on `|z - (3/2 + iT)| ≤ 1`: the convexity bound for `Re z ≤ 1`, the bounds
  of `NumberTheory/Zeta/RightOfOne` for `1 ≤ Re z ≤ 9/8`, the Euler product beyond, and the
  global bound for `ζ` of PrimeNumberTheoremAnd; and `‖H(3/2 + iT)‖ ≥ m > 0`.

## Main results

* `RankinSelberg.rankinOf_conj`, `RankinSelberg.poleRemovedExt_conj`: reflection.
* `RankinSelberg.poleRemovedExt_differentiable`, `RankinSelberg.poleRemovedExt_one`,
  `RankinSelberg.rankinOf_one_ne_zero`: `H` is entire and does not vanish at `1`.
* `RankinSelberg.poleRemovedExt_growth`: `‖H(z)‖ ≤ C (2 + |T|)³` near `3/2 + iT`.
* `RankinSelberg.poleRemovedExt_center_lower`: `‖H(3/2 + iT)‖ ≥ m > 0`.
-/

@[expose] public section

open Complex Filter Topology Set

namespace AnalyticRankExpDecay.RankinSelberg

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-! ### Reflection -/

theorem localFactorOf_conj (hB : SymSquareBase Φ) (g : HolomorphicNewform) (p : Nat.Primes)
    (z : ℂ) :
    symmetricSquareLocalFactorOf Φ g p ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (symmetricSquareLocalFactorOf Φ g p z) := by
  rw [localFactorOf_eq, localFactorOf_eq, map_inv₀, ← (symPoly_good hB g p).eval_conj]
  congr 2
  have harg : (((p : ℕ) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_natCast]

theorem symmetricSquareLOf_conj (hB : SymSquareBase Φ) (g : HolomorphicNewform) (s : ℂ) :
    symmetricSquareLOf Φ g ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (symmetricSquareLOf Φ g s) := by
  have hL := differentiable_symmetricSquareLOf hB g
  have hg_an : AnalyticOnNhd ℂ (fun z => (starRingEnd ℂ) (symmetricSquareLOf Φ g
      ((starRingEnd ℂ) z))) univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr (hL _)).differentiableWithinAt) isOpen_univ
  have hgz : ∀ z : ℂ, 1 < z.re →
      (starRingEnd ℂ) (symmetricSquareLOf Φ g ((starRingEnd ℂ) z)) = symmetricSquareLOf Φ g z := by
    intro z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by rwa [Complex.conj_re]
    have h1 := (hasProd_symmetricSquareLOf hB g hz).map (starRingEnd ℂ) Complex.continuous_conj
    have h2 := hasProd_symmetricSquareLOf hB g hz'
    have h3 : (fun p : Nat.Primes => symmetricSquareLocalFactorOf Φ g p ((starRingEnd ℂ) z)) =
        (starRingEnd ℂ) ∘ fun p : Nat.Primes => symmetricSquareLocalFactorOf Φ g p z := by
      funext p; exact localFactorOf_conj hB g p z
    rw [h3] at h2
    rw [h2.unique h1, Complex.conj_conj]
  have heq : EqOn (fun z => (starRingEnd ℂ) (symmetricSquareLOf Φ g ((starRingEnd ℂ) z)))
      (symmetricSquareLOf Φ g) univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq (hL.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ
      (mem_univ (2 : ℂ))
      (eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)) hgz)
  have := congrArg (starRingEnd ℂ) (heq (mem_univ s))
  simpa using this

theorem rankinOf_conj (hB : SymSquareBase Φ) (g : HolomorphicNewform) (s : ℂ) :
    rankinOf Φ g ((starRingEnd ℂ) s) = (starRingEnd ℂ) (rankinOf Φ g s) := by
  rw [rankinOf, rankinOf, riemannZeta_conj, symmetricSquareLOf_conj hB g, map_mul]

/-! ### The entire function `H(s) = (s - 1) F(s)` -/

/-- `(s - 1) F(s)`. -/
noncomputable def poleRemoved (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  (s - 1) * rankinOf Φ g s

/-- `(s - 1) F(s)` with its value at `1` replaced by the limit. -/
noncomputable def poleRemovedExt (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) : ℂ → ℂ :=
  Function.update (poleRemoved Φ g) 1 (limUnder (𝓝[≠] 1) (poleRemoved Φ g))

theorem poleRemovedExt_of_ne (g : HolomorphicNewform) {s : ℂ} (hs : s ≠ 1) :
    poleRemovedExt Φ g s = (s - 1) * rankinOf Φ g s := by
  rw [poleRemovedExt, Function.update_of_ne hs, poleRemoved]

theorem poleRemovedExt_one (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    poleRemovedExt Φ g 1 ≠ 0 ∧ Tendsto (poleRemoved Φ g) (𝓝[≠] 1) (𝓝 (poleRemovedExt Φ g 1)) := by
  obtain ⟨c, hc, ht⟩ := hB.rankinPole g
  have ht' : Tendsto (poleRemoved Φ g) (𝓝[≠] 1) (𝓝 c) := ht
  have hl : poleRemovedExt Φ g 1 = c := by
    rw [poleRemovedExt, Function.update_self]
    exact ht'.limUnder_eq
  rw [hl]
  exact ⟨hc, ht'⟩

theorem poleRemovedExt_differentiable (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    Differentiable ℂ (poleRemovedExt Φ g) := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · obtain ⟨-, ht⟩ := poleRemovedExt_one hB g
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ‖poleRemoved Φ g z‖ ≤ ‖poleRemovedExt Φ g 1‖ + 1 := by
      have := ht.norm.eventually (gt_mem_nhds (lt_add_one ‖poleRemovedExt Φ g 1‖))
      exact this.mono fun z hz => hz.le
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    have hd : DifferentiableOn ℂ (poleRemoved Φ g) (Metric.ball (1 : ℂ) r \ {1}) := by
      intro z hz
      have hz1 : z ≠ 1 := hz.2
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (rankinOf_differentiableAt hB g hz1))).differentiableWithinAt
    have hb : BddAbove (norm ∘ poleRemoved Φ g '' (Metric.ball (1 : ℂ) r \ {1})) := by
      refine ⟨‖poleRemovedExt Φ g 1‖ + 1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hball (Metric.mem_ball.mp hz.1) hz.2
    have := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds (1 : ℂ) hr) hd hb
    exact (this 1 (Metric.mem_ball_self hr)).differentiableAt (Metric.ball_mem_nhds _ hr)
  · have heq : poleRemoved Φ g =ᶠ[𝓝 s] poleRemovedExt Φ g := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact (poleRemovedExt_of_ne g hz).symm
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (rankinOf_differentiableAt hB g hs)).congr_of_eventuallyEq heq.symm

theorem poleRemovedExt_conj (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ} (hs : s ≠ 1) :
    poleRemovedExt Φ g ((starRingEnd ℂ) s) = (starRingEnd ℂ) (poleRemovedExt Φ g s) := by
  have hs' : (starRingEnd ℂ) s ≠ 1 := by
    intro h; apply hs; simpa using congrArg (starRingEnd ℂ) h
  rw [poleRemovedExt_of_ne g hs', poleRemovedExt_of_ne g hs, rankinOf_conj hB g, map_mul, map_sub,
      map_one]

theorem poleRemovedExt_eq_zero_iff (g : HolomorphicNewform) {s : ℂ} (hs : s ≠ 1) :
    poleRemovedExt Φ g s = 0 ↔ rankinOf Φ g s = 0 := by
  rw [poleRemovedExt_of_ne g hs, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hs)]

theorem logDeriv_poleRemovedExt (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ} (hs : s ≠ 1)
    (hF : rankinOf Φ g s ≠ 0) :
    logDeriv (poleRemovedExt Φ g) s = 1 / (s - 1) + logDeriv (rankinOf Φ g) s := by
  have heq : (fun z => (z - 1) * rankinOf Φ g z) =ᶠ[𝓝 s] poleRemovedExt Φ g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact (poleRemovedExt_of_ne g hz).symm
  have h1 : logDeriv (poleRemovedExt Φ g) s = logDeriv (fun z => (z - 1) * rankinOf Φ g z) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.symm.deriv_eq, heq.symm.eq_of_nhds]
  have hd : HasDerivAt (fun z => (z - 1) * rankinOf Φ g z)
      (1 * rankinOf Φ g s + (s - 1) * deriv (rankinOf Φ g) s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (rankinOf_differentiableAt hB g hs).hasDerivAt
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [h1, logDeriv_apply, hd.deriv, logDeriv_apply]
  field_simp

theorem rankinOf_one_ne_zero (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    rankinOf Φ g 1 ≠ 0 := by
  obtain ⟨c, hc, ht⟩ := hB.rankinPole g
  have hZ := riemannZeta_residue_one
  have hL : Tendsto (symmetricSquareLOf Φ g) (𝓝[≠] 1) (𝓝 (symmetricSquareLOf Φ g 1)) :=
    ((differentiable_symmetricSquareLOf hB g) 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hZ.mul hL
  have he : (fun s => (s - 1) * riemannZeta s * symmetricSquareLOf Φ g s) =
      fun s => (s - 1) * (riemannZeta s * symmetricSquareLOf Φ g s) := by
    funext s; ring
  rw [he, one_mul] at hprod
  have := tendsto_nhds_unique hprod ht
  rw [rankinOf, this]
  exact mul_ne_zero riemannZeta_one_ne_zero hc

/-! ### Growth -/

/-- `‖L(σ + it)‖ ≤ C (1 + |t|)` for `1/2 ≤ σ ≤ 5/2`. -/
theorem exists_norm_symmetricSquareLOf_le (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 5 / 2 →
      ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) := by
  obtain ⟨C₁, hC₁⟩ := hB.convexity g (1 / 4) (by norm_num)
  obtain ⟨c, hc, hzeta⟩ := ZetaNear1BndExact
  set C := max C₁ (c ^ 4) with hCdef
  have hre : ∀ σ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).re = σ := fun σ t => by simp
  have h₁ : ∀ σ t : ℝ, 1 - 4 * (1 / 8 : ℝ) ≤ σ → σ ≤ 1 →
      ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 : ℝ) := by
    intro σ t hσ hσ'
    have hb := hC₁ σ t (by linarith) hσ'
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hexp : (1 + |t|) ^ (3 * (1 - σ) / 2 + 1 / 4) ≤ (1 + |t|) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1t (by linarith)
    have hC₁0 : 0 ≤ C₁ := by
      have h := hC₁ 1 0 (by norm_num) le_rfl
      simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
      exact (norm_nonneg _).trans h
    calc _ ≤ C₁ * (1 + |t|) ^ (3 * (1 - σ) / 2 + 1 / 4) := hb
      _ ≤ C * (1 + |t|) ^ (1 : ℝ) := by
          gcongr
          exact le_max_left _ _
  have h₂ : ∀ σ t : ℝ, 1 < σ → σ ≤ 1 + 4 * (1 / 8 : ℝ) →
      ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (σ - 1) ^ (-(4 : ℝ)) := by
    intro σ t hσ hσ'
    have hb :=
        (norm_symmetricSquareLOf_le_and_norm_inv_le hB g (s := (σ : ℂ) + (t : ℂ) * I)
        (by rw [hre]; exact hσ)).1
    rw [hre] at hb
    have hz := hzeta σ ⟨hσ, by linarith⟩
    have hpos : 0 < σ - 1 := by linarith
    calc _ ≤ ‖riemannZeta (σ : ℂ)‖ ^ 4 := hb
      _ ≤ (c / (σ - 1)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz 4
      _ = c ^ 4 * (σ - 1) ^ (-(4 : ℝ)) := by
          rw [Real.rpow_neg hpos.le, div_pow, div_eq_mul_inv]
          norm_cast
      _ ≤ C * (σ - 1) ^ (-(4 : ℝ)) := by
          gcongr
          exact le_max_right _ _
  obtain ⟨C', hC'0, hC'⟩ := Zeta.exists_norm_le_of_rightOfOne_strip
    (differentiable_symmetricSquareLOf hB g) (r := 1 / 8) (by norm_num)
                                                               (by norm_num) (by norm_num) h₁ h₂
  set Z := ‖riemannZeta ((9 / 8 : ℝ) : ℂ)‖ ^ 4 with hZ
  refine ⟨max C' Z, le_max_of_le_left hC'0, fun σ t hσ hσ' => ?_⟩
  have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  rcases le_or_gt σ (9 / 8) with h | h
  · have := hC' σ t (by norm_num at hσ ⊢; linarith) (by norm_num at h ⊢; linarith)
    rw [Real.rpow_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hb :=
      (norm_symmetricSquareLOf_le_and_norm_inv_le hB g (s := (σ : ℂ) + (t : ℂ) * I)
      (by rw [hre]; linarith)).1
    rw [hre] at hb
    have hmono : ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta ((9 / 8 : ℝ) : ℂ)‖ :=
      (norm_zeta_strict_mono_ofReal (by norm_num) h).le
    calc _ ≤ ‖riemannZeta (σ : ℂ)‖ ^ 4 := hb
      _ ≤ Z := pow_le_pow_left₀ (norm_nonneg _) hmono 4
      _ ≤ max C' Z * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C' Z * (1 + |t|) :=
          mul_le_mul_of_nonneg_left h1t (le_max_of_le_left hC'0)

/-- `‖H(z)‖ ≤ C (2 + |T|)³` on `‖z - (3/2 + iT)‖ ≤ 1`. -/
theorem poleRemovedExt_growth (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ z : ℂ, ‖z - (3 / 2 + (T : ℂ) * I)‖ ≤ 1 →
      ‖poleRemovedExt Φ g z‖ ≤ C * (2 + |T|) ^ 3 := by
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_symmetricSquareLOf_le hB g
  -- the compact part
  have hK : IsCompact (Metric.closedBall (3 / 2 : ℂ) 3) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (poleRemovedExt_differentiable hB g).continuous.continuousOn
  refine ⟨max (max M 1) (4 * CL + 1), by positivity, fun T z hz => ?_⟩
  have h2T : (1 : ℝ) ≤ (2 + |T|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg T])
  have hzre : |z.re - 3 / 2| ≤ 1 := by
    have := Complex.abs_re_le_norm (z - (3 / 2 + (T : ℂ) * I))
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at this
    norm_num at this
    linarith
  have hzim : |z.im - T| ≤ 1 := by
    have := Complex.abs_im_le_norm (z - (3 / 2 + (T : ℂ) * I))
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at this
    norm_num at this
    linarith
  rcases lt_or_ge |T| 2 with hT | hT
  · have hzK : z ∈ Metric.closedBall (3 / 2 : ℂ) 3 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : ‖(T : ℂ) * I‖ = |T| := by simp
      calc ‖z - 3 / 2‖ = ‖(z - (3 / 2 + (T : ℂ) * I)) + (T : ℂ) * I‖ := by ring_nf
        _ ≤ ‖z - (3 / 2 + (T : ℂ) * I)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 3 := by linarith
    calc ‖poleRemovedExt Φ g z‖ ≤ M := hM z hzK
      _ ≤ max (max M 1) (4 * CL + 1) := le_max_of_le_left (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2T
  · have hz1 : z ≠ 1 := by
      intro h; rw [h] at hzim; simp only [one_im, zero_sub, abs_neg] at hzim
      rw [abs_le] at hzim; cases abs_cases T <;> linarith
    rw [poleRemovedExt_of_ne g hz1, rankinOf, norm_mul, norm_mul]
    -- the three factors
    have hA : ‖z - 1‖ ≤ 2 + |T| := by
      have : ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ ≤ 1 / 2 + |T| := by
        refine (norm_add_le _ _).trans ?_
        simp
      calc ‖z - 1‖ = ‖(z - (3 / 2 + (T : ℂ) * I)) + ((1 / 2 : ℂ) + (T : ℂ) * I)‖ := by ring_nf
        _ ≤ ‖z - (3 / 2 + (T : ℂ) * I)‖ + ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 2 + |T| := by linarith
    have hZ : ‖riemannZeta z‖ ≤ 4 * (2 + |T|) := by
      have := GlobalBound (s := z - (3 / 2 + (T : ℂ) * I)) (by simpa using hz) hT
      have e : z - (3 / 2 + (T : ℂ) * I) + 3 / 2 + I * (T : ℂ) = z := by ring
      rw [e] at this
      linarith [abs_nonneg T]
    have hL : ‖symmetricSquareLOf Φ g z‖ ≤ CL * (2 + |T|) := by
      have e : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I := (Complex.re_add_im z).symm
      have := hCL z.re z.im (by linarith [abs_le.mp hzre]) (by linarith [abs_le.mp hzre])
      rw [← e] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hCL0)
      have : |z.im| ≤ |T| + 1 := by
        have := abs_sub_abs_le_abs_sub z.im T
        linarith
      linarith
    calc ‖z - 1‖ * (‖riemannZeta z‖ * ‖symmetricSquareLOf Φ g z‖)
        ≤ (2 + |T|) * ((4 * (2 + |T|)) * (CL * (2 + |T|))) := by
          gcongr
      _ = 4 * CL * (2 + |T|) ^ 3 := by ring
      _ ≤ max (max M 1) (4 * CL + 1) * (2 + |T|) ^ 3 := by
          gcongr
          exact (by linarith : 4 * CL ≤ 4 * CL + 1).trans (le_max_right _ _)

/-- `‖H(3/2 + iT)‖ ≥ m > 0`. -/
theorem poleRemovedExt_center_lower (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    ∃ m : ℝ, 0 < m ∧ ∀ T : ℝ, m ≤ ‖poleRemovedExt Φ g (3 / 2 + (T : ℂ) * I)‖ := by
  set z3 := ‖riemannZeta 3 / riemannZeta (3 / 2)‖ with hz3
  set Z := ‖riemannZeta ((3 / 2 : ℝ) : ℂ)‖ ^ 4 with hZ
  have hz3pos : 0 < z3 := by
    rw [hz3]
    refine norm_pos_iff.mpr (div_ne_zero ?_ ?_)
    · exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    · exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hZpos : 0 < Z := by
    rw [hZ]
    have : riemannZeta ((3 / 2 : ℝ) : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    positivity
  refine ⟨1 / 2 * z3 * Z⁻¹, by positivity, fun T => ?_⟩
  set c : ℂ := 3 / 2 + (T : ℂ) * I with hc
  have hcre : c.re = 3 / 2 := by simp [hc]
  have hc1 : c ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hcre] at this; norm_num at this
  rw [poleRemovedExt_of_ne g hc1, rankinOf, norm_mul, norm_mul]
  have hA : 1 / 2 ≤ ‖c - 1‖ := by
    have := Complex.abs_re_le_norm (c - 1)
    rw [sub_re, hcre, one_re] at this
    norm_num at this ⊢
    linarith
  have hZeta : z3 ≤ ‖riemannZeta c‖ := by
    have := ZetaFixedLowerBound T
    rw [ge_iff_le, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm] at this
    rw [hz3, hc, mul_comm (T : ℂ) I]
    exact this
  have hLc : Z⁻¹ ≤ ‖symmetricSquareLOf Φ g c‖ := by
    have hb := (norm_symmetricSquareLOf_le_and_norm_inv_le hB g (s := c) (by rw [hcre]; norm_num)).2
    rw [hcre, norm_inv] at hb
    have hLne : symmetricSquareLOf Φ g c ≠ 0 :=
        symmetricSquareLOf_ne_zero hB g (by rw [hcre]; norm_num)
    have hpos : 0 < ‖symmetricSquareLOf Φ g c‖ := norm_pos_iff.mpr hLne
    rw [inv_le_comm₀ hZpos hpos]
    exact hb
  calc 1 / 2 * z3 * Z⁻¹ ≤ ‖c - 1‖ * (‖riemannZeta c‖ * ‖symmetricSquareLOf Φ g c‖) := by
        rw [mul_assoc]
        exact mul_le_mul hA (mul_le_mul hZeta hLc (by positivity) (norm_nonneg _))
          (by positivity) (norm_nonneg _)

end AnalyticRankExpDecay.RankinSelberg

end
