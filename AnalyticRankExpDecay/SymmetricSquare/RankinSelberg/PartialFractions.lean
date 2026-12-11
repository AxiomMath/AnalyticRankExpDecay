module

public import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.Growth

import PrimeNumberTheoremAnd.StrongPNT

/-!
# Local partial fractions for `H(s) = (s - 1) ζ(s) L(s, sym² g)`

We apply the Landau / Borel–Carathéodory lemma of PrimeNumberTheoremAnd (`StrongPNT.FinalBound`:
for `f` analytic on the closed unit disc with `f(0) = 1`, finitely many zeros and `‖f‖ ≤ B` on
radius `5/6`, `f'/f(z) = ∑_{|ρ| ≤ 3/4} m_ρ/(z - ρ) + O(log B)` for `|z| ≤ 2/3`) to
`f(w) = H(w + c)/H(c)`, `c = 3/2 + iT`, using `‖H‖ ≪ (2 + |T|)³` and `‖H(c)‖ ≫ 1`
(`RankinSelberg.poleRemovedExt_growth`, `RankinSelberg.poleRemovedExt_center_lower`):

`H'/H(z) = ∑_{H(ρ) = 0, |ρ - c| ≤ 3/4} m_ρ/(z - ρ) + O(log(3 + |T|))` for `|z - c| ≤ 2/3`.

This replaces the Hadamard product, and with it the functional equation, which is not assumed
here, in Humphries–Thorner's proof of their zero-free region (Theorem 5.1, §5.1).

## Main results

* `RankinSelberg.local_partial_fractions`: the identity above, with the zeros counted with their
  analytic orders.
-/

@[expose] public section

open Complex Filter Topology Set

namespace AnalyticRankExpDecay.RankinSelberg

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-- The centre `3/2 + iT`. -/
noncomputable def stripCenter (T : ℝ) : ℂ := 3 / 2 + (T : ℂ) * I

theorem stripCenter_im (T : ℝ) : (stripCenter T).im = T := by simp [stripCenter]

theorem poleRemovedExt_stripCenter_ne_zero (hB : SymSquareBase Φ) (g : HolomorphicNewform) (T : ℝ) :
    poleRemovedExt Φ g (stripCenter T) ≠ 0 := by
  obtain ⟨m, hm, hlow⟩ := poleRemovedExt_center_lower hB g
  intro h
  have := hlow T
  rw [← stripCenter, h, norm_zero] at this
  linarith

theorem analyticOrder_ne_top (hB : SymSquareBase Φ) (g : HolomorphicNewform) (ρ : ℂ) :
    analyticOrderAt (poleRemovedExt Φ g) ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ (poleRemovedExt Φ g) univ :=
    (poleRemovedExt_differentiable hB g).differentiableOn.analyticOnNhd isOpen_univ
  refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (stripCenter 0))
    (mem_univ ρ) ?_
  rw [(han (stripCenter 0) (mem_univ _)).analyticOrderAt_eq_zero.mpr
      (poleRemovedExt_stripCenter_ne_zero hB g 0)]
  simp

theorem one_le_analyticOrderNat (hB : SymSquareBase Φ) (g : HolomorphicNewform) {ρ : ℂ}
    (hρ : poleRemovedExt Φ g ρ = 0) : 1 ≤ analyticOrderNatAt (poleRemovedExt Φ g) ρ := by
  have han : AnalyticAt ℂ (poleRemovedExt Φ g) ρ :=
      (poleRemovedExt_differentiable hB g).analyticAt ρ
  have hne := analyticOrder_ne_top hB g ρ
  have h0 : analyticOrderAt (poleRemovedExt Φ g) ρ ≠ 0 := by
    rw [Ne, han.analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  unfold analyticOrderNatAt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at h0 ⊢
  simp only [ENat.toNat_natCast]
  have : n ≠ 0 := by rintro rfl; exact h0 rfl
  omega

/-- **Local partial fractions** for `H`. -/
theorem local_partial_fractions (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∃ W : Finset ℂ,
      (∀ ρ ∈ W, poleRemovedExt Φ g ρ = 0 ∧ ‖ρ - stripCenter T‖ ≤ 3 / 4) ∧
      (∀ ρ : ℂ, poleRemovedExt Φ g ρ = 0 → ‖ρ - stripCenter T‖ ≤ 3 / 4 → ρ ∈ W) ∧
      ∀ z : ℂ, ‖z - stripCenter T‖ ≤ 2 / 3 → poleRemovedExt Φ g z ≠ 0 →
        ‖logDeriv (poleRemovedExt Φ g) z -
            ∑ ρ ∈ W, (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ)‖ ≤
          K * Real.log (3 + |T|) := by
  obtain ⟨C, hC, hgrowth⟩ := poleRemovedExt_growth hB g
  obtain ⟨m, hm, hlow⟩ := poleRemovedExt_center_lower hB g
  set r' : ℝ := 2 / 3
  set r : ℝ := 3 / 4
  set R' : ℝ := 4 / 5
  set R : ℝ := 5 / 6
  set K0 : ℝ := 16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))
    with hK0
  have hK0pos : 0 < K0 := by
    have : 0 < Real.log (R / R') := Real.log_pos (by norm_num)
    have : 0 < R ^ 2 / R' - R' := by norm_num
    positivity
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := C / m + 2 with hA
  have hApos : 1 < A := by rw [hA]; have := div_pos hC hm; linarith
  refine ⟨K0 * (Real.log A / Real.log 3 + 3), by
    have := Real.log_pos hApos; positivity, fun T => ?_⟩
  set c := stripCenter T with hc
  have hHc : poleRemovedExt Φ g c ≠ 0 := poleRemovedExt_stripCenter_ne_zero hB g T
  set f : ℂ → ℂ := fun w => poleRemovedExt Φ g (w + c) / poleRemovedExt Φ g c with hf
  have hHd := poleRemovedExt_differentiable hB g
  have hshift : ∀ w, AnalyticAt ℂ (fun w => poleRemovedExt Φ g (w + c)) w := fun w =>
    AnalyticAt.comp (g := poleRemovedExt Φ g) (f := fun w => w + c) (hHd.analyticAt (w + c))
      (analyticAt_id.add analyticAt_const)
  have hfAn : ∀ w, AnalyticAt ℂ f w := fun w => (hshift w).div_const
  have hf0 : f 0 = 1 := by simp [hf, hHc]
  have hfz : ∀ w, f w = 0 ↔ poleRemovedExt Φ g (w + c) = 0 := fun w => by
    simp [hf, div_eq_zero_iff, hHc]
  -- finitely many zeros in the closed unit disc
  have hfin : (SetOfZeros 1 f).Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    have zerosSubset : SetOfZeros 1 f ⊆ Metric.closedBall (0 : ℂ) 1 := fun _ hx => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
    obtain ⟨x, hxK, hacc⟩ :=
      hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) zerosSubset
    have hfeq : Set.EqOn f 0 univ := by
      refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure (fun w _ => hfAn w)
        isPreconnected_univ (z₀ := x) (mem_univ x) ?_
      simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun w h => h.2)
    have := hfeq (mem_univ 0)
    rw [hf0] at this
    exact one_ne_zero this
  -- the bound
  set B : ℝ := C * (2 + |T|) ^ 3 / m + 2 with hBdef
  have hB1 : 1 < B := by rw [hBdef]; have : 0 ≤ C * (2 + |T|) ^ 3 / m := by positivity
                         linarith
  have hfB : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ B := by
    intro w hw
    have hw1 : ‖(w + c) - stripCenter T‖ ≤ 1 := by
      rw [← hc, add_sub_cancel_right]; linarith [show ‖w‖ ≤ 5 / 6 from hw]
    have h1 := hgrowth T (w + c) hw1
    have h2 := hlow T
    rw [← stripCenter, ← hc] at h2
    rw [hf, norm_div]
    have hpos : 0 < ‖poleRemovedExt Φ g c‖ := norm_pos_iff.mpr hHc
    calc ‖poleRemovedExt Φ g (w + c)‖ / ‖poleRemovedExt Φ g c‖ ≤ C * (2 + |T|) ^ 3 / m :=
          div_le_div₀ (by positivity) h1 hm h2
      _ ≤ B := by rw [hBdef]; linarith
  have hlogB : Real.log B ≤ (Real.log A / Real.log 3 + 3) * Real.log (3 + |T|) := by
    have hT3 : 3 ≤ 3 + |T| := by linarith [abs_nonneg T]
    have hL3 : Real.log 3 ≤ Real.log (3 + |T|) := Real.log_le_log (by norm_num) hT3
    have hBle : B ≤ A * (3 + |T|) ^ 3 := by
      rw [hBdef, hA, add_mul, div_mul_eq_mul_div]
      have h1 : C * (2 + |T|) ^ 3 / m ≤ C * (3 + |T|) ^ 3 / m := by
        gcongr; linarith
      have h2 : (2 : ℝ) ≤ 2 * (3 + |T|) ^ 3 := by
        have : (1 : ℝ) ≤ (3 + |T|) ^ 3 := one_le_pow₀ (by linarith)
        linarith
      linarith
    have h0 : 0 < 3 + |T| := by linarith
    calc Real.log B ≤ Real.log (A * (3 + |T|) ^ 3) := Real.log_le_log (by linarith) hBle
      _ = Real.log A + 3 * Real.log (3 + |T|) := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; norm_num
      _ ≤ Real.log A / Real.log 3 * Real.log (3 + |T|) + 3 * Real.log (3 + |T|) := by
          have hlA : 0 ≤ Real.log A := (Real.log_pos hApos).le
          have : Real.log A ≤ Real.log A / Real.log 3 * Real.log (3 + |T|) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
            exact mul_le_mul_of_nonneg_left hL3 hlA
          linarith
      _ = (Real.log A / Real.log 3 + 3) * Real.log (3 + |T|) := by ring
  have r_lt_one : r < 1 := by norm_num
  set Z := (finiteSetOfZeros_mono r_lt_one hfin).toFinset with hZ
  refine ⟨Z.image (· + c), ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
    have hw' := (finiteSetOfZeros_mono r_lt_one hfin).mem_toFinset.mp hw
    refine ⟨(hfz w).mp hw'.2, ?_⟩
    rw [add_sub_cancel_right]; exact hw'.1
  · intro ρ hρ hρc
    refine Finset.mem_image.mpr ⟨ρ - c, ?_, by ring⟩
    refine (finiteSetOfZeros_mono r_lt_one hfin).mem_toFinset.mpr ⟨hρc, ?_⟩
    rw [hfz]; simpa using hρ
  · intro z hz hHz
    set w := z - c with hw
    have hwz : w + c = z := by rw [hw]; ring
    have hwmem : w ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' f := by
      refine ⟨by simpa [Metric.mem_closedBall, hw, ← hc] using hz, fun h => ?_⟩
      have := (hfz w).mp h.2
      rw [hwz] at this
      exact hHz this
    have hFB := FinalBound hB1 (by norm_num : (0 : ℝ) < r') (by norm_num : r' < r) r_lt_one
      (by norm_num : r < R') (by norm_num : R' < R) (by norm_num : R < 1)
      (fun w _ => hfAn w) hf0 hfin hfB hwmem
    -- translate
    have hderiv : deriv f w / f w = logDeriv (poleRemovedExt Φ g) z := by
      have hd : HasDerivAt f (deriv (poleRemovedExt Φ g) (w + c) / poleRemovedExt Φ g c) w := by
        have := ((hHd (w + c)).hasDerivAt.comp w ((hasDerivAt_id w).add_const c))
        simpa [hf, Function.comp_def] using this.div_const (poleRemovedExt Φ g c)
      rw [hd.deriv, logDeriv_apply, ← hwz]
      simp only [hf]
      field_simp
    have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (w - ρ) =
        ∑ ρ ∈ Z.image (· + c), (analyticOrderNatAt (poleRemovedExt Φ g) ρ : ℂ) / (z - ρ) := by
      rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hord : analyticOrderNatAt f ρ = analyticOrderNatAt (poleRemovedExt Φ g) (ρ + c) := by
        rw [hf, analyticOrderNatAt_fun_div_const hHc (hshift ρ),
          analyticOrderNatAt_fun_comp_add_right]
      rw [hord, ← hwz]
      congr 1
      ring
    rw [hderiv, hsum] at hFB
    calc _ ≤ K0 * Real.log B := hFB
      _ ≤ K0 * ((Real.log A / Real.log 3 + 3) * Real.log (3 + |T|)) :=
          mul_le_mul_of_nonneg_left hlogB hK0pos.le
      _ = _ := by ring

end AnalyticRankExpDecay.RankinSelberg

end
