module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Coeff
import Mathlib.Tactic.TypeStar

/-!
# `q`-expansions of functions on `ℍ` of arbitrary width

`HasQExp φ W c` says that `φ(τ) = ∑ₙ c(n) e(nτ/W)` for every `τ ∈ ℍ`. The functions met in the
separation argument at a squareful prime (slashes of twists, of Atkin–Lehner images, of level
raises) are not modular forms for one group, and their expansions are read at several widths
(`q`, `M`, `q p^r`), so they are handled through this predicate. The coefficients are unique
(identity theorem for power series on the punctured disc), and the predicate is stable under
linear combinations, real translations, dilations `τ ↦ d τ`, `τ ↦ τ / d` and widening `W ↦ d W`;
the last two spread the coefficients by `d` (`spread`).

## Main definitions

* `HasQExp φ W c`: `φ` has the width-`W` expansion with coefficients `c`.
* `qCoeff φ W`: the coefficients, when an expansion exists.
* `spread d c`: `n ↦ c (n / d)` on the multiples of `d`, `0` elsewhere.

## Main results

* `HasQExp.unique`: the coefficients of an expansion are unique.
* `HasQExp.translate`, `HasQExp.widen`, `HasQExp.comp_scale`, `HasQExp.comp_scale_inv`: the
  expansions of translates, dilates and widenings.
* `hasQExp_slashCoeff`: `cc g σ` is the width-`q` expansion of `g ∣ σ`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane
open scoped ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

/-- `φ(τ) = ∑ c(n) e(nτ/W)` on `ℍ`. -/
def HasQExp (φ : ℍ → ℂ) (W : ℝ) (c : ℕ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n => c n * Function.Periodic.qParam W τ ^ n) (φ τ)

open Classical in
/-- The width-`W` coefficients of `φ` (zero if `φ` has no expansion). -/
def qCoeff (φ : ℍ → ℂ) (W : ℝ) : ℕ → ℂ :=
  if h : ∃ c, HasQExp φ W c then h.choose else 0

/-- `c` spread by `d`: `n ↦ c (n / d)` on multiples of `d`, `0` elsewhere. -/
def spread (d : ℕ) (c : ℕ → ℂ) : ℕ → ℂ := fun n => if d ∣ n then c (n / d) else 0

variable {φ ψ : ℍ → ℂ} {W : ℝ} {c c' : ℕ → ℂ}

/-- A power series `∑ d n zⁿ` summing to `0` on the punctured unit disc has zero coefficients. -/
private theorem coeff_eq_zero_of_hasSum_zero {d : ℕ → ℂ}
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun n => d n * z ^ n) 0) : d = 0 := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ d with hp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hz : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0
    have hzn : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr1
    have ht := (hd _ hz hzn).summable.tendsto_atTop_zero.norm
    refine p.le_radius_of_tendsto (l := 0) ?_
    simp only [norm_zero] at ht
    refine ht.congr fun n => ?_
    simp [hp]
  have hpos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hrad
  have hps := p.hasFPowerSeriesOnBall hpos
  have hsum : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → p.sum z = 0 := by
    intro z hz hz1
    rw [FormalMultilinearSeries.sum]
    have := (hd z hz hz1).tsum_eq
    rw [← this]
    congr 1
    ext n
    simp [hp, mul_comm]
  have hev : p.sum =ᶠ[nhdsWithin 0 {0}ᶜ] 0 := by
    have : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ one_pos
    filter_upwards [inter_mem_nhdsWithin {0}ᶜ this] with z hz
    exact hsum z hz.1 (by simpa using hz.2)
  have h0 : p.sum 0 = 0 := by
    have hc := hps.hasFPowerSeriesAt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    have hc2 : Filter.Tendsto p.sum (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact tendsto_nhds_unique hc hc2
  have hev' : p.sum =ᶠ[nhds 0] 0 := by
    have := (eventually_nhdsWithin_iff.mp hev)
    filter_upwards [this] with z hz
    by_cases h : z = 0
    · subst h; simpa using h0
    · exact hz h
  have hzero : HasFPowerSeriesAt 0 p 0 := hps.hasFPowerSeriesAt.congr hev'
  have hp0 := hzero.eq_zero
  funext n
  have := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => ‖q n‖) hp0
  simpa [hp, FormalMultilinearSeries.ofScalars_norm] using this

/-- **Uniqueness of `q`-expansions** of positive width. -/
theorem HasQExp.unique (hW : 0 < W) (h : HasQExp φ W c) (h' : HasQExp φ W c') : c = c' := by
  have hd := coeff_eq_zero_of_hasSum_zero (d := fun n => c n - c' n) fun z hz hz1 => by
    set τ : ℍ := ⟨Function.Periodic.invQParam W z,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one hW hz1 hz⟩
    have hτ : Function.Periodic.qParam W (τ : ℂ) = z :=
      Function.Periodic.qParam_right_inv hW.ne' hz
    have := (h τ).sub (h' τ)
    rw [sub_self, hτ] at this
    simpa [sub_mul] using this
  funext n
  exact sub_eq_zero.mp (congrFun hd n)

/-- `qCoeff` returns the coefficients of any expansion. -/
theorem HasQExp.qCoeff_eq (hW : 0 < W) (h : HasQExp φ W c) : qCoeff φ W = c := by
  have hex : ∃ c, HasQExp φ W c := ⟨c, h⟩
  rw [qCoeff, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique hW h

/-- An expansion of `φ` is one of every function equal to `φ`. -/
theorem HasQExp.congr_fun (h : HasQExp φ W c) (hφ : ∀ τ, φ τ = ψ τ) : HasQExp ψ W c :=
  fun τ => hφ τ ▸ h τ

/-- Replace the coefficient sequence by an equal one. -/
theorem HasQExp.congr_coeff {φ : ℍ → ℂ} {W : ℝ} {c c' : ℕ → ℂ} (h : HasQExp φ W c)
    (hc : c = c') : HasQExp φ W c' := hc ▸ h

/-- Expansions are compatible with scalar multiplication. -/
theorem HasQExp.const_mul (h : HasQExp φ W c) (r : ℂ) :
    HasQExp (fun τ => r * φ τ) W (fun n => r * c n) := fun τ => by
  simpa [mul_assoc] using (h τ).mul_left r

/-- Expansions are compatible with finite sums. -/
theorem HasQExp.sum {ι : Type*} (s : Finset ι) {Φ : ι → ℍ → ℂ} {C : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, HasQExp (Φ i) W (C i)) :
    HasQExp (fun τ => ∑ i ∈ s, Φ i τ) W (fun n => ∑ i ∈ s, C i n) := fun τ => by
  simpa [Finset.sum_mul] using hasSum_sum fun i hi => h i hi τ

/-- Translation by a real `t`: the `n`-th coefficient is multiplied by `e(n t / W)`. -/
theorem HasQExp.translate (h : HasQExp φ W c) (t : ℝ) :
    HasQExp (fun τ => φ (t +ᵥ τ)) W
      (fun n => c n * cexp (2 * Real.pi * Complex.I * n * t / W)) := by
  intro τ
  refine (h (t +ᵥ τ)).congr_fun fun n => ?_
  simp only [Function.Periodic.qParam, coe_vadd, ← Complex.exp_nat_mul, mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

private theorem qParam_mul_pow (W : ℝ) (d : ℕ) [NeZero d] (z : ℂ) (m : ℕ) :
    Function.Periodic.qParam (d * W) z ^ (d * m) = Function.Periodic.qParam W z ^ m := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [pow_mul]
  congr 1
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rcases eq_or_ne (W : ℂ) 0 with hW | hW
  · simp [hW]
  · field_simp

/-- Widening: an expansion of width `W` is one of width `d W`, spread by `d`. -/
theorem HasQExp.widen (h : HasQExp φ W c) (d : ℕ) [NeZero d] :
    HasQExp φ (d * W) (spread d c) := by
  intro τ
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ (NeZero.ne d)
  refine (hinj.hasSum_iff fun n hn => ?_).mp ?_
  · have : ¬ d ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [spread, this]
  · refine (h τ).congr_fun fun m => ?_
    simp only [Function.comp_apply, spread, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne d)), qParam_mul_pow]

/-- The dilation `τ ↦ d τ` spreads the coefficients by `d`. -/
theorem HasQExp.comp_scale (h : HasQExp φ W c) (d : ℕ) [NeZero d] :
    HasQExp (fun τ => φ (TauCeti.scaleGL d • τ)) W (spread d c) := by
  intro τ
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ (NeZero.ne d)
  refine (hinj.hasSum_iff fun n hn => ?_).mp ?_
  · have : ¬ d ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [spread, this]
  · refine (h (TauCeti.scaleGL d • τ)).congr_fun fun m => ?_
    simp only [Function.comp_apply, spread, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne d)), TauCeti.coe_scaleGL_smul]
    congr 1
    rw [pow_mul]
    congr 1
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    ring

/-- The dilation `τ ↦ τ / d` multiplies the width by `d`. -/
theorem HasQExp.comp_scale_inv (h : HasQExp φ W c) (d : ℕ) [NeZero d] :
    HasQExp (fun τ => φ ((TauCeti.scaleGL d)⁻¹ • τ)) (d * W) c := by
  intro τ
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hσ : (((TauCeti.scaleGL d)⁻¹ • τ : ℍ) : ℂ) = (τ : ℂ) / d := by
    have := congrArg ((↑) : ℍ → ℂ) (smul_inv_smul (TauCeti.scaleGL d) τ)
    rw [TauCeti.coe_scaleGL_smul] at this
    rw [eq_div_iff hd, mul_comm, this]
  refine (h ((TauCeti.scaleGL d)⁻¹ • τ)).congr_fun fun m => ?_
  rw [hσ]
  congr 2
  simp only [Function.Periodic.qParam]
  congr 1
  rw [mul_div_assoc, mul_div_assoc, div_div]
  push_cast
  rfl

/-- `cc g σ` is the width-`q` expansion of `g ∣ σ`. -/
theorem hasQExp_slashCoeff (g : HolomorphicNewform) (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    HasQExp (⇑g.f ∣[(g.k : ℤ)] σ) g.q (Hecke.slashCoeff g σ) :=
  fun τ => Hecke.hasSum_slashCoeff g σ τ

/-! ### Spreading coefficients -/

theorem spread_const_mul (d : ℕ) (K : ℂ) (c : ℕ → ℂ) :
    spread d (fun n => K * c n) = fun n => K * spread d c n := by
  funext n; simp only [spread]; split_ifs <;> simp

/-- Spreading by `p^v` at `p^E n`, `p ∤ n`. -/
theorem spread_pow_mul {p : ℕ} (hp : p.Prime) (c : ℕ → ℂ) (v E : ℕ) {n : ℕ} (hn : ¬ p ∣ n) :
    spread (p ^ v) c (p ^ E * n) = if v ≤ E then c (p ^ (E - v) * n) else 0 := by
  simp only [spread]
  by_cases h : v ≤ E
  · rw [ite_eq_left h, ite_eq_left (dvd_mul_of_dvd_left (pow_dvd_pow p h) _)]
    congr 1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos _), Nat.add_sub_cancel_left]
  · rw [ite_eq_right h, ite_eq_right]
    intro hd
    have h1 : p ^ (E + 1) ∣ p ^ E * n := (pow_dvd_pow p (by omega)).trans hd
    rw [pow_succ] at h1
    exact hn (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos E) h1)

theorem spread_zero (d : ℕ) (c : ℕ → ℂ) : spread d c 0 = c 0 := by
  simp [spread]

theorem spread_mul_self {d : ℕ} (hd : 0 < d) (c : ℕ → ℂ) (n : ℕ) : spread d c (d * n) = c n := by
  simp [spread, Nat.mul_div_cancel_left _ hd]

theorem spread_spread {d e : ℕ} (hd : 0 < d) (he : 0 < e) (c : ℕ → ℂ) :
    spread d (spread e c) = spread (d * e) c := by
  funext n
  simp only [spread]
  by_cases h : d * e ∣ n
  · obtain ⟨r, rfl⟩ := h
    rw [ite_eq_left (by rw [mul_assoc]; exact dvd_mul_right _ _), mul_assoc,
      Nat.mul_div_cancel_left _ hd, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ he,
      ← mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hd he), ite_eq_left (dvd_mul_right _ _)]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · obtain ⟨m, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left _ hd] at h2
      exact absurd (mul_dvd_mul_left d h2) h
    · rfl
    · rfl

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
