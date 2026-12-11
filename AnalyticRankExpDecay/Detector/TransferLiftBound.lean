module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Detector.TransferLift

/-!
# Pointwise and seminorm bounds for the transfer lift

Let `I^ext = [a_e, a_f]` and let `W` be smooth near `I^ext × (0, ∞)` with
`|∂_y^h 𝒟_n^m W(y, n)| ≤ A` for `h ≤ 32`, `m ≤ 12`, `y ∈ I^ext`, `n ≥ 1/2`, where
`𝒟 H(x) = x H'(x)`. Then every mixed derivative `∂_y^h 𝒟_n^m (𝒯_Y W)` of the transfer lift is at
most `C A` at every point of `ℝ²`, with `C` depending only on the cutoff parameters, and hence
the transfer seminorm satisfies `𝓜(𝒯_Y W) ≤ C A`.

The proof extends the logarithmic-derivative calculus of `AnalyticRankExpDecay.Detector.TransferLift` to
functions smooth only on the positive half-line and to the mixed operator `∂_y^h 𝒟_n^m`
(a mixed Leibniz formula), and combines it with the uniform cutoff bounds
`exists_norm_iteratedDeriv_liftMultiplier_le`.

## Main results

* `logarithmicDerivative_iterate_exp_path_pos`: `𝒟^m f (x e^t) = ∂_t^m f(x e^t)` for `f` smooth
  on `(0, ∞)`.
* `transferLift_pointwise_and_seminorm_le`: the pointwise and seminorm bounds above.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3 (the seminorm `𝓜`).
-/

@[expose] public section

namespace AnalyticRankExpDecay.Detector

open Filter Finset Set MeasureTheory

open scoped ContDiff Topology

/-! ### Mixed logarithmic-derivative machinery

The operator `𝒟 H (x) = x H'(x)` (`logarithmicDerivative`) is the logarithmic differential
operator. We collect the pointwise (on the positive domain) and joint versions of the facts
proved globally in `AnalyticRankExpDecay.Detector.TransferLift`, ending with the mixed derivative identity used
by the transfer seminorm.
-/

/-- Logarithmic differentiation preserves smoothness on every open domain. -/
private theorem logarithmicDerivative_contDiffOn {f : ℝ → ℂ} {U : Set ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hU : IsOpen U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logarithmicDerivative f) U := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x 1) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply (contDiffOn_const (c := (1:ℝ)))
  have hd' : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) U := by
    apply hd.congr
    intro x hx
    have hh := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def, id_eq] using (hh.comp_hasDerivAt x (hasDerivAt_id x)).deriv
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id).mul hd'

/-- Every logarithmic iterate is smooth on the same open domain. -/
private theorem logarithmicDerivative_iterate_contDiffOn {f : ℝ → ℂ} {U : Set ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hU : IsOpen U) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((logarithmicDerivative^[m]) f) U := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact logarithmicDerivative_contDiffOn ih hU

/-- The exponential-path formula needs smoothness only on the positive domain. -/
theorem logarithmicDerivative_iterate_exp_path_pos {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (m : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((logarithmicDerivative^[m]) f) (x*Real.exp t) =
      iteratedDeriv m (fun s => f (x*Real.exp s)) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hs := (logarithmicDerivative_iterate_contDiffOn hf isOpen_Ioi m).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hx (Real.exp_pos t)))
    have hh := (hs.differentiableAt (by simp)).hasDerivAt.scomp t
      ((Real.hasDerivAt_exp t).const_mul x)
    have he : logarithmicDerivative ((logarithmicDerivative^[m]) f) (x*Real.exp t) =
        deriv (fun s => ((logarithmicDerivative^[m]) f) (x*Real.exp s)) t := by
      simpa only [logarithmicDerivative, Complex.real_smul, Function.comp_def] using hh.deriv.symm
    rw [he]
    simp_rw [ih]
    rw [iteratedDeriv_succ]

/-- Logarithmic Leibniz on the positive domain requires no extension across zero. -/
private theorem logarithmicDerivative_iterate_mul_pos {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi 0)) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ((logarithmicDerivative^[m]) (fun y => f y*g y)) x =
      ∑ k ∈ range (m+1), (m.choose k:ℂ)*((logarithmicDerivative^[k]) f) x *
        ((logarithmicDerivative^[m-k]) g) x := by
  have he {F : ℝ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi 0)) (k : ℕ) :
      ((logarithmicDerivative^[k]) F) x = iteratedDeriv k (fun s => F (x*Real.exp s)) 0 := by
    simpa only [Real.exp_zero, mul_one] using logarithmicDerivative_iterate_exp_path_pos hF k hx 0
  rw [he (hf.mul hg) m]
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun s => x*Real.exp s) := contDiff_const.mul Real.contDiff_exp
  have hc {F : ℝ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi 0)) :
      ContDiffAt ℝ m (fun s => F (x*Real.exp s)) 0 := by
    have ht : x*Real.exp 0 ∈ Ioi (0:ℝ) := mul_pos hx (Real.exp_pos 0)
    exact ((hF.contDiffAt (isOpen_Ioi.mem_nhds ht)).comp 0 hp.contDiffAt).of_le
      (by exact_mod_cast (le_top : (m:ℕ∞) ≤ ⊤))
  rw [iteratedDeriv_fun_mul (hc hf) (hc hg)]
  simp_rw [he hf, he hg]

/-- Complex-valued partial derivatives retain joint smoothness on an open real domain. -/
private theorem complex_smooth_iteratedPartialFirst {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv k (fun y => F (y,p.2)) p.1) U := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ
        (fun q : ℝ × ℝ => iteratedDeriv k (fun y => F (y,q.2)) q.1) p (1,0)) U :=
      (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    apply hd.congr
    intro p hp
    have hh := ((ih.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun y : ℝ => (y,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa only [iteratedDeriv_succ, Function.comp_def] using (hh.comp_hasDerivAt p.1 hc).deriv

/-- The same joint regularity holds for spatial partials of a complex-valued function. -/
private theorem complex_smooth_iteratedPartialSecond {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv k (fun r => F (p.1,r)) p.2) U := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F (p.2,p.1))
      (Prod.swap ⁻¹' U) :=
    hF.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun p hp => hp)
  have hi := complex_smooth_iteratedPartialFirst hs (hU.preimage continuous_swap) k
  exact hi.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun p hp => hp)

/-- Logarithmic partial derivatives retain joint smoothness on an open set. -/
private theorem logarithmicPartial_iterate_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((logarithmicDerivative^[m]) (fun x => F (p.1,x))) p.2) U := by
  induction m with
  | zero => exact hF
  | succ m ih =>
    have hd := complex_smooth_iteratedPartialSecond ih hU 1
    have hh := (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd).mul hd
    simpa only [Function.iterate_succ_apply', logarithmicDerivative, iteratedDeriv_one,
        Function.comp_def, Complex.ofRealCLM_apply] using hh

/-- Mixed ordinary/logarithmic derivatives retain joint smoothness on an open set. -/
private theorem mixedLogarithmic_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (h m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => iteratedDeriv h
      (fun y => ((logarithmicDerivative^[m]) (fun x => F (y,x))) p.2) p.1) U :=
  complex_smooth_iteratedPartialFirst (logarithmicPartial_iterate_contDiffOn hF hU m) hU h

/-- Mixed differentiation in the order used by the transfer norm. -/
private noncomputable def mixedLogarithmicDerivative (h m : ℕ) (W : ℝ → ℝ → ℂ) (y n : ℝ) : ℂ :=
  iteratedDeriv h (fun z : ℝ => ((logarithmicDerivative^[m]) (fun t : ℝ => W z t)) n) y

/-- Joint smoothness implies joint smoothness of each mixed derivative. -/
private theorem mixedLogarithmicDerivative_contDiffOn {W : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) U) (hU : IsOpen U) (h m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (mixedLogarithmicDerivative h m W)) U :=
  mixedLogarithmic_contDiffOn hW hU h m

/-- Mixed derivatives are local on open rectangles, without smoothness assumptions. -/
private theorem mixedLogarithmicDerivative_eqOn {F G : ℝ → ℝ → ℂ} {U V : Set ℝ}
    (he : EqOn (Function.uncurry F) (Function.uncurry G) (U ×ˢ V))
    (hU : IsOpen U) (hV : IsOpen V) (h m : ℕ) :
    EqOn (Function.uncurry (mixedLogarithmicDerivative h m F))
      (Function.uncurry (mixedLogarithmicDerivative h m G)) (U ×ˢ V) := by
  rintro ⟨y,n⟩ ⟨hy,hn⟩
  have hs : EqOn (fun z => ((logarithmicDerivative^[m]) (fun t => F z t)) n)
      (fun z => ((logarithmicDerivative^[m]) (fun t => G z t)) n) U := by
    intro z hz
    exact LogJet.logarithmicDerivative_iterate_eqOn (f := fun t => F z t) (g := fun t => G z t)
      (fun x hx => he (show (z,x) ∈ U ×ˢ V from ⟨hz,hx⟩)) hV m hn
  exact hs.iteratedDeriv_of_isOpen hU h hy

/-- Joint local equality determines each mixed derivative. -/
private theorem mixedLogarithmicDerivative_eventuallyEq {F G : ℝ → ℝ → ℂ} {y n : ℝ}
    (he : Function.uncurry F =ᶠ[𝓝 (y, n)] Function.uncurry G) (h m : ℕ) :
    mixedLogarithmicDerivative h m F y n = mixedLogarithmicDerivative h m G y n := by
  obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_prod_iff.mp (show
    {p | Function.uncurry F p = Function.uncurry G p} ∈ 𝓝 y ×ˢ 𝓝 n by
      rwa [← nhds_prod_eq])
  obtain ⟨U,hUS,hU,hy⟩ := mem_nhds_iff.mp hS
  obtain ⟨V,hVT,hV,hn⟩ := mem_nhds_iff.mp hT
  exact mixedLogarithmicDerivative_eqOn (F := F) (G := G)
    (fun p hp => hST (show p ∈ S ×ˢ T from ⟨hUS hp.1,hVT hp.2⟩))
    hU hV h m (show (y,n) ∈ U ×ˢ V from ⟨hy,hn⟩)

/-- Every mixed derivative of the zero function vanishes. -/
private theorem mixedLogarithmicDerivative_zero (h m : ℕ) (y n : ℝ) :
    mixedLogarithmicDerivative h m (fun _ _ => 0) y n = 0 := by
  simp [mixedLogarithmicDerivative, LogJet.logarithmicDerivative_iterate_const]

/-- Off a closed support container, all mixed derivatives vanish. -/
private theorem mixedLogarithmicDerivative_zero_off_closed {W : ℝ → ℝ → ℂ} {K : Set (ℝ × ℝ)}
    (hK : IsClosed K) (hs : Function.support (Function.uncurry W) ⊆ K)
    (h m : ℕ) {y n : ℝ} (hp : (y, n) ∉ K) :
    mixedLogarithmicDerivative h m W y n = 0 := by
  rw [← mixedLogarithmicDerivative_zero h m y n]
  apply mixedLogarithmicDerivative_eventuallyEq
  filter_upwards [hK.isOpen_compl.mem_nhds hp] with p hp
  change W p.1 p.2 = 0
  by_contra hn
  exact hp (hs hn)

/-- Explicit upper bounds control the real transfer supremum. -/
private theorem transferSeminorm_le {W : ℝ → ℝ → ℂ} {A : ℝ}
    (hb : ∀ h ≤ 32, ∀ m ≤ 12, ∀ y n, ‖mixedLogarithmicDerivative h m W y n‖ ≤ A) :
    transferSeminorm W ≤ A := by
  apply csSup_le
  · exact ⟨_, 0, by norm_num, 0, by norm_num, 0, 0, rfl⟩
  · rintro r ⟨h,hh,m,hm,y,n,rfl⟩
    exact hb h hh m hm y n

/-- Full mixed Leibniz formula on a positive numerator domain. -/
private theorem mixedLogarithmicDerivative_mul {F G : ℝ → ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.Ioi 0))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (U ×ˢ Set.Ioi 0))
    (h m : ℕ) {y n : ℝ} (hy : y ∈ U) (hn : 0 < n) :
    mixedLogarithmicDerivative h m (fun z x => F z x*G z x) y n =
      ∑ k ∈ range (m+1), ∑ i ∈ range (h+1),
        (m.choose k:ℂ)*(h.choose i:ℂ)*mixedLogarithmicDerivative i k F y n *
          mixedLogarithmicDerivative (h-i) (m-k) G y n := by
  have hs {W : ℝ → ℝ → ℂ}
      (hw : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ Set.Ioi 0)) (z : ℝ) (hz : z ∈ U) :
      ContDiffOn ℝ (⊤ : ℕ∞) (W z) (Set.Ioi 0) :=
    hw.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨hz,hx⟩)
  have hp {W : ℝ → ℝ → ℂ}
      (hw : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ Set.Ioi 0)) (k : ℕ) :
      ContDiffAt ℝ h (fun z => ((logarithmicDerivative^[k]) (fun t => W z t)) n) y := by
    have ht := (logarithmicPartial_iterate_contDiffOn hw (hU.prod isOpen_Ioi) k).contDiffAt
      ((hU.prod isOpen_Ioi).mem_nhds (show (y,n) ∈ U ×ˢ Set.Ioi (0:ℝ) from ⟨hy,hn⟩))
    have ht' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z => ((logarithmicDerivative^[k]) (fun t => W z t)) n) y :=
      ht.comp y (contDiffAt_id.prodMk contDiffAt_const)
    exact ht'.of_le (by exact_mod_cast (le_top : (h:ℕ∞) ≤ ⊤))
  have he : (fun z => ((logarithmicDerivative^[m]) (fun x => F z x*G z x)) n) =ᶠ[𝓝 y]
      (fun z => ∑ k ∈ range (m+1), (m.choose k:ℂ)*((logarithmicDerivative^[k]) (fun t => F z t)) n *
        ((logarithmicDerivative^[m-k]) (fun t => G z t)) n) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact logarithmicDerivative_iterate_mul_pos (hs hF z hz) (hs hG z hz) m hn
  unfold mixedLogarithmicDerivative
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_sum (fun k _ =>
    (contDiffAt_const.mul (hp hF k)).mul (hp hG (m-k)))]
  apply sum_congr rfl
  intro k hk
  simp_rw [mul_assoc (m.choose k:ℂ)]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hp hF k) (hp hG (m-k)), mul_sum]

/-- The cutoff-only multiplier is jointly smooth for every numerator length. -/
private theorem liftMultiplier_contDiff (ae a₀ a₁ af Y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      (averagingCutoff ae a₀ a₁ af p.1:ℂ)*(lowerCoefficientCutoff p.2:ℂ)*
        (numeratorCutoff (p.2/Y):ℂ)) := by
  exact ((Complex.ofRealCLM.contDiff.comp
    ((averagingCutoff_contDiff ae a₀ a₁ af).comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (lowerCoefficientCutoff_contDiff.comp contDiff_snd))).mul
        (Complex.ofRealCLM.contDiff.comp
          (numeratorCutoff_contDiff.comp (contDiff_snd.div_const Y)))

/-- A fixed derivative order of the lift is bounded by restricted raw-profile bounds. -/
private theorem transferLift_mixed_bound {ae a₀ a₁ af : ℝ}
    (he : ae < a₀) (hf : a₁ < af) (h m : ℕ) :
    ∃ C > 0, ∀ (Y A : ℝ) (W : ℝ → ℝ → ℂ), 0 ≤ A →
      (∀ p ∈ Set.Icc ae af ×ˢ Set.Ioi (0:ℝ),
        ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry W) p) →
      (∀ i ≤ h, ∀ k ≤ m, ∀ y ∈ Set.Icc ae af, ∀ n ≥ (1/2:ℝ),
        ‖mixedLogarithmicDerivative i k W y n‖ ≤ A) →
      ∀ y n, ‖mixedLogarithmicDerivative h m (transferLift ae a₀ a₁ af Y W) y n‖ ≤ C*A := by
  choose B hB hb using (fun i k => exists_norm_iteratedDeriv_liftMultiplier_le he hf i k)
  let C : ℝ := ∑ k ∈ range (m+1), ∑ i ∈ range (h+1),
    (m.choose k:ℝ)*(h.choose i:ℝ)*B i k
  have hC : 0 < C := by
    apply sum_pos'
    · intro k hk
      apply sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hB i k).le
    · refine ⟨0, by simp, ?_⟩
      apply sum_pos'
      · intro i hi
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hB i 0).le
      · exact ⟨0,by simp,by simpa using hB 0 0⟩
  refine ⟨C,hC,?_⟩
  intro Y A W hA hW hw y n
  let L := transferLift ae a₀ a₁ af Y W
  change ‖mixedLogarithmicDerivative h m L y n‖ ≤ C*A
  have hL : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry L) := transferLift_contDiff_of he hf W hW
  have hc : Continuous (fun p : ℝ × ℝ => ‖mixedLogarithmicDerivative h m L p.1 p.2‖) :=
    (contDiffOn_univ.mp (mixedLogarithmicDerivative_contDiffOn hL.contDiffOn isOpen_univ h
        m)).continuous.norm
  have hsupp : Function.support (Function.uncurry L) ⊆ Set.Icc ae af ×ˢ Set.Ici (1/2:ℝ) := by
    intro p hp
    change transferLift ae a₀ a₁ af Y W p.1 p.2 ≠ 0 at hp
    by_cases hh : ae < p.1 ∧ p.1 < af ∧ 1/2 < p.2
    · exact ⟨⟨hh.1.le,hh.2.1.le⟩,hh.2.2.le⟩
    · exact False.elim (hp (by rw [transferLift, ite_eq_right hh]))
  have hout (z x : ℝ) (hp : (z,x) ∉ Set.Icc ae af ×ˢ Set.Ici (1/2:ℝ)) :
      ‖mixedLogarithmicDerivative h m L z x‖ ≤ C*A := by
    rw [mixedLogarithmicDerivative_zero_off_closed (isClosed_Icc.prod isClosed_Ici) hsupp h m hp,
      norm_zero]
    exact mul_nonneg hC.le hA
  have hin (z x : ℝ) (hz : z ∈ Set.Ioo ae af) (hx : (1/2:ℝ) < x) :
      ‖mixedLogarithmicDerivative h m L z x‖ ≤ C*A := by
    let M : ℝ → ℝ → ℂ := fun t u => (averagingCutoff ae a₀ a₁ af t:ℂ)*
      (lowerCoefficientCutoff u:ℂ)*(numeratorCutoff (u/Y):ℂ)
    have hM : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) := liftMultiplier_contDiff ae a₀ a₁ af Y
    have heq : L = (fun t u => M t u*W t u) := by
      funext t u
      dsimp [L,M]
      rw [transferLift_eq_product he hf]
      ring
    rw [heq, mixedLogarithmicDerivative_mul isOpen_Ioo hM.contDiffOn
      (show ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (Set.Ioo ae af ×ˢ Set.Ioi 0) from
        fun p hp => (hW p ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩).contDiffWithinAt) h m hz (by linarith)]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ range (m+1), ∑ i ∈ range (h+1),
          (m.choose k:ℝ)*(h.choose i:ℝ)*B i k*A := by
        apply sum_le_sum
        intro k hk
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        simp only [norm_mul, Complex.norm_natCast]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hb i k Y z x)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        · exact hw (h-i) (Nat.sub_le _ _) (m-k) (Nat.sub_le _ _) z ⟨hz.1.le,hz.2.le⟩ x hx.le
        · exact norm_nonneg _
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hB i k).le
      _ = C*A := by simp only [C, sum_mul]
  by_cases hab : ae < af
  · by_cases hp : (y,n) ∈ Set.Icc ae af ×ˢ Set.Ici (1/2:ℝ)
    · have hclosed : IsClosed {p : ℝ × ℝ | ‖mixedLogarithmicDerivative h m L p.1 p.2‖ ≤ C*A} :=
        isClosed_le hc continuous_const
      have hcl : Set.Icc ae af ×ˢ Set.Ici (1/2:ℝ) ⊆
          closure (Set.Ioo ae af ×ˢ Set.Ioi (1/2:ℝ)) := by
        rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioi (1/2:ℝ)]
      have hsub : closure (Set.Ioo ae af ×ˢ Set.Ioi (1/2:ℝ)) ⊆
          {p : ℝ × ℝ | ‖mixedLogarithmicDerivative h m L p.1 p.2‖ ≤ C*A} :=
        closure_minimal (fun p hp => hin p.1 p.2 hp.1 hp.2) hclosed
      apply hsub (a := (y,n))
      exact hcl hp
    · exact hout y n hp
  · have hz : L = fun _ _ => 0 := by
      funext z x
      dsimp [L,transferLift]
      rw [ite_eq_right (by intro hh; exact hab (hh.1.trans hh.2.1))]
    rw [hz, mixedLogarithmicDerivative_zero, norm_zero]
    exact mul_nonneg hC.le hA

/-- **Pointwise and seminorm bounds for the transfer lift.** There is one constant `C > 0`
(depending on `a_e, a₀, a₁, a_f` only) such that for every `Y`, `A ≥ 0` and every `W` smooth at
each point of `I^ext × (0, ∞)` with `|∂_y^h 𝒟_n^m W(y, n)| ≤ A` for `h ≤ 32`, `m ≤ 12`,
`y ∈ I^ext`, `n ≥ 1/2`, every mixed derivative `∂_y^h 𝒟_n^m (𝒯_Y W)` (`h ≤ 32`, `m ≤ 12`) is at
most `C A` at every point, and `𝓜(𝒯_Y W) ≤ C A`. -/
theorem transferLift_pointwise_and_seminorm_le {ae a₀ a₁ af : ℝ} (he : ae < a₀)
    (hf : a₁ < af) :
    ∃ C > 0, ∀ (Y A : ℝ) (W : ℝ → ℝ → ℂ), 0 ≤ A →
      (∀ p ∈ Set.Icc ae af ×ˢ Set.Ioi (0:ℝ),
        ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry W) p) →
      (∀ h ≤ 32, ∀ m ≤ 12, ∀ y ∈ Set.Icc ae af, ∀ n ≥ (1/2:ℝ),
        ‖iteratedDeriv h (fun z : ℝ => ((logarithmicDerivative^[m]) (fun t : ℝ => W z t)) n) y‖
          ≤ A) →
      (∀ h ≤ 32, ∀ m ≤ 12, ∀ y n : ℝ,
        ‖iteratedDeriv h (fun z : ℝ =>
          ((logarithmicDerivative^[m]) (fun t : ℝ => transferLift ae a₀ a₁ af Y W z t)) n) y‖
            ≤ C * A) ∧
      transferSeminorm (transferLift ae a₀ a₁ af Y W) ≤ C * A := by
  choose B hB hb using (fun h m => transferLift_mixed_bound he hf h m)
  let C : ℝ := ∑ h ∈ range 33, ∑ m ∈ range 13, B h m
  have hC : 0 < C := by
    apply sum_pos'
    · intro h hh
      exact sum_nonneg (fun m hm => (hB h m).le)
    · refine ⟨0,by simp,?_⟩
      exact sum_pos' (fun m hm => (hB 0 m).le) ⟨0,by simp,hB 0 0⟩
  refine ⟨C,hC,?_⟩
  intro Y A W hA hW hw
  have hpt : ∀ h ≤ 32, ∀ m ≤ 12, ∀ y n : ℝ,
      ‖mixedLogarithmicDerivative h m (transferLift ae a₀ a₁ af Y W) y n‖ ≤ C * A := by
    intro h hh m hm y n
    apply (hb h m Y A W hA hW (fun i hi k hk y hy n hn => by
      simpa [mixedLogarithmicDerivative] using
        hw i (hi.trans hh) k (hk.trans hm) y hy n hn) y n).trans
    apply mul_le_mul_of_nonneg_right _ hA
    calc
      B h m ≤ ∑ k ∈ range 13, B h k := single_le_sum
          (fun k _ => (hB h k).le) (mem_range.mpr (by omega))
      _ ≤ C := single_le_sum (f := fun h => ∑ k ∈ range 13, B h k)
          (fun h _ => sum_nonneg (fun k _ => (hB h k).le)) (mem_range.mpr (by omega))
  refine ⟨fun h hh m hm y n => by simpa [mixedLogarithmicDerivative] using hpt h hh m hm y n, ?_⟩
  exact transferSeminorm_le hpt

end AnalyticRankExpDecay.Detector
