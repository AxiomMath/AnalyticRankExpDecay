module

public import AnalyticRankExpDecay.Shimura.Defs

import PrimeNumberTheoremAnd.StrongPNT

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.PhragmenLindelof
import AnalyticRankExpDecay.NumberTheory.Zeta.Inverse
import Mathlib.Tactic.Lemma

/-!
# Facts about `ζ` used by the comparison `F_g = R_g / ζ^{(q)}`

The values and bounds of the Riemann zeta function needed to divide the Rankin–Selberg function
by `ζ^{(q)}(w)`: it does not vanish at `1/2` (by the integral formula `ζ(s) = 1 + 1/(s-1) -
s ∫_1^∞ {u} u^{-s-1} du`) or on the imaginary axis (functional equation); `(w - 1) ζ(w)` is entire;
on the line `Re s = -δ` it is bounded below by `c |t|^{1/2 + δ}` (functional equation, the
reflection formula for `|Γ(1 + δ - it)|`, and `|1/ζ(1 + δ + it)| ≤ ζ(1 + δ)`); and the zeros of
`1 - 4^{-w}` and `1 - p^{-w}` (`p` odd) meet only at `0`, since `log p / log 2 ∉ ℚ`.

## Main results

* `riemannZeta_half_ne_zero`: `ζ(1/2) ≠ 0`.
* `riemannZeta_I_mul_ne_zero`: `ζ(it) ≠ 0` for `t ≠ 0`.
* `differentiable_zetaReg`: `(w - 1) ζ(w)` is entire.
* `exists_norm_riemannZeta_left_lower`: `|ζ(-δ + it)| ≥ c |t|^{1/2 + δ}` for `|t| ≥ 1`.
* `eq_zero_of_four_cpow_eq_one_of_prime_cpow_eq_one`: `4^{-w} = 1 ∧ p^{-w} = 1 → w = 0`.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open Filter Topology Set MeasureTheory

open scoped ComplexOrder

/-- `ζ(1/2) < 0`, via PrimeNumberTheoremAnd's `ZetaAltFormula`:
`ζ(s) = 1 + 1/(s-1) - s ∫_1^∞ {u} u^{-s-1} du` for `Re s > 0`, `s ≠ 1`. -/
theorem riemannZeta_half_ne_zero : riemannZeta (1 / 2) ≠ 0 := by
  rw [ZetaAltFormula (by norm_num) (by norm_num), riemannZeta1]
  set g : ℝ → ℝ := fun u => Int.fract u * u ^ (-(3 / 2 : ℝ)) with hg
  have hint : ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ) - 1) =
      ((∫ u in Ioi (1 : ℝ), g u : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans one_pos hu)
    simp only [hg, Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_cpow hu0]
    norm_num
  have hnn : 0 ≤ ∫ u in Ioi (1 : ℝ), g u := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans one_pos hu)
    exact mul_nonneg (Int.fract_nonneg u) (Real.rpow_nonneg hu0 _)
  rw [hint]
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  norm_num at hre
  linarith

/-- `2 ‖cos z‖ ≥ |e^{Im z} - e^{-Im z}|`. -/
private lemma norm_cos_ge (z : ℂ) :
    |Real.exp z.im - Real.exp (-z.im)| / 2 ≤ ‖Complex.cos z‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  rw [norm_div, Complex.norm_two]
  have := abs_norm_sub_norm_le (Complex.exp (-z * I)) (-Complex.exp (z * I))
  rw [norm_neg, h1, h2, sub_neg_eq_add, add_comm] at this
  linarith

private lemma abs_exp_sub_exp_neg (y : ℝ) :
    |Real.exp y - Real.exp (-y)| = Real.exp |y| - Real.exp (-|y|) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    rw [sub_nonneg]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [abs_of_nonpos h, neg_neg, abs_of_nonpos]
    · ring
    · rw [sub_nonpos]; exact Real.exp_le_exp.mpr (by linarith)

theorem riemannZeta_I_mul_ne_zero {t : ℝ} (ht : t ≠ 0) : riemannZeta ((t : ℂ) * Complex.I) ≠ 0 := by
  set s : ℂ := 1 - (t : ℂ) * I with hs
  have hsre : s.re = 1 := by simp [hs]
  have hsim : s.im = -t := by simp [hs]
  have h1s : (t : ℂ) * I = 1 - s := by rw [hs]; ring
  have hfe := riemannZeta_one_sub (s := s)
    (fun n hn => by
      have := congrArg Complex.re hn
      rw [hsre] at this; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    (fun h => by
      have := congrArg Complex.im h
      rw [hsim] at this; simp only [one_im, neg_eq_zero] at this; exact ht this)
  rw [h1s, hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num [Real.pi_ne_zero])]; exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  · intro h
    have hc := norm_cos_ge (Real.pi * s / 2)
    rw [h, norm_zero] at hc
    have him : (↑Real.pi * s / 2).im = -(Real.pi * t / 2) := by simp [hsim]; ring
    rw [him, abs_exp_sub_exp_neg] at hc
    have hy : 0 < |-(Real.pi * t / 2)| := by
      rw [abs_pos]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) two_ne_zero)
    have : Real.exp (-|-(Real.pi * t / 2)|) < Real.exp |-(Real.pi * t / 2)| :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (by rw [hsre])

theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := 1) Filter.univ_mem]
  constructor
  · intro w hw
    have hw1 : w ≠ 1 := hw.2
    refine (DifferentiableAt.differentiableWithinAt ?_)
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) w :=
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw1))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
    simp [zetaReg, hs]
  · rw [continuousAt_iff_punctured_nhds]
    have h1 : zetaReg 1 = 1 := by simp [zetaReg]
    rw [h1]
    refine riemannZeta_residue_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    simp [zetaReg, hs']

/-- `‖Γ(1 - it)‖² |sinh(πt)| = π|t|` (reflection formula). -/
private lemma norm_Gamma_one_sub_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - (t : ℂ) * I)‖ ^ 2 * |Real.sinh (Real.pi * t)| = Real.pi * |t| := by
  set z : ℂ := (t : ℂ) * I with hz
  have hz0 : z ≠ 0 := mul_ne_zero (by exact_mod_cast ht) I_ne_zero
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hadd : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
  have hconj : ‖Complex.Gamma (z + 1)‖ = ‖Complex.Gamma (1 - z)‖ := by
    have : 1 - z = starRingEnd ℂ (z + 1) := by apply Complex.ext <;> simp [hz]
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  have hsin : Complex.sin (Real.pi * z) = (Real.sinh (Real.pi * t) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * I by rw [hz]; push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
    intro h
    rw [Real.sinh_eq] at h
    have he : Real.exp (Real.pi * t) = Real.exp (-(Real.pi * t)) := by linarith
    have := Real.exp_injective he
    exact mul_ne_zero Real.pi_ne_zero ht (by linarith)
  have hsinn : ‖Complex.sin (Real.pi * z)‖ = |Real.sinh (Real.pi * t)| := by
    rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hn := congrArg norm hrefl
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    hsinn] at hn
  have hzn : ‖z‖ = |t| := by rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have habs : 0 < |Real.sinh (Real.pi * t)| := abs_pos.mpr hsh
  calc ‖Complex.Gamma (1 - z)‖ ^ 2 * |Real.sinh (Real.pi * t)|
      = ‖Complex.Gamma (z + 1)‖ * ‖Complex.Gamma (1 - z)‖ * |Real.sinh (Real.pi * t)| := by
        rw [hconj]; ring
    _ = ‖z‖ * (‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖) * |Real.sinh (Real.pi * t)| := by
        rw [hadd, norm_mul]; ring
    _ = |t| * (Real.pi / |Real.sinh (Real.pi * t)|) * |Real.sinh (Real.pi * t)| := by
        rw [hn, hzn]
    _ = Real.pi * |t| := by field_simp

theorem exists_norm_riemannZeta_left_lower {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c * |t| ^ (1 / 2 + δ) ≤ ‖riemannZeta (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set Z := ‖riemannZeta ((1 + δ : ℝ) : ℂ)‖ with hZdef
  have hZ : 0 < Z := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  set P : ℝ := (2 * Real.pi) ^ (-(1 + δ)) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨2 * P * Real.exp (-10) * (1 / 2) / Z, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < |t| := by linarith
  have htne : t ≠ 0 := abs_pos.mp ht0
  set s : ℂ := ((1 + δ : ℝ) : ℂ) - (t : ℂ) * I with hs
  have hsre : s.re = 1 + δ := by simp [hs]
  have hsim : s.im = -t := by simp [hs]
  have h1s : -(δ : ℂ) + (t : ℂ) * I = 1 - s := by rw [hs]; push_cast; ring
  have hfe := riemannZeta_one_sub (s := s)
    (fun n hn => by
      have := congrArg Complex.re hn
      rw [hsre] at this; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    (fun h => by
      have := congrArg Complex.re h
      rw [hsre] at this; simp at this; linarith)
  rw [h1s, hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two]
  have hcp : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = P := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hsre, hPdef]
  rw [hcp]
  -- the zeta factor
  have hzs : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith))
  have hzeta : 1 / Z ≤ ‖riemannZeta s‖ := by
    have h := norm_inv_riemannZeta_le (s := s) (by rw [hsre]; linarith)
    rw [hsre, norm_inv] at h
    rw [one_div]
    exact (inv_le_comm₀ hzs hZ).mp h
  -- the Gamma factor
  have hG := AnalyticRankExpDecay.Stirling.norm_Gamma_mul_rpow_le_add (z := 1 - (t : ℂ) * I)
    (by simp) (θ := δ) hδ.le
  have hzθ : 1 - (t : ℂ) * I + (δ : ℂ) = s := by rw [hs]; push_cast; ring
  rw [hzθ] at hG
  have hnorm1 : |t| ≤ ‖1 - (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (1 - (t : ℂ) * I); simpa using this
  have htd : |t| ^ δ ≤ ‖1 - (t : ℂ) * I‖ ^ δ := Real.rpow_le_rpow ht0.le hnorm1 hδ.le
  set X := ‖Complex.Gamma (1 - (t : ℂ) * I)‖ with hX
  have hGs : Real.exp (-10) * (X * |t| ^ δ) ≤ ‖Complex.Gamma s‖ := by
    have h' : X * |t| ^ δ ≤ Real.exp 10 * ‖Complex.Gamma s‖ :=
      (mul_le_mul_of_nonneg_left htd (norm_nonneg _)).trans hG
    calc Real.exp (-10) * (X * |t| ^ δ) ≤ Real.exp (-10) * (Real.exp 10 * ‖Complex.Gamma s‖) := by
          gcongr
      _ = ‖Complex.Gamma s‖ := by rw [← mul_assoc, ← Real.exp_add]; norm_num
  -- the cosine factor
  set u := Real.exp (Real.pi * |t| / 2) with hu
  set v := Real.exp (-(Real.pi * |t| / 2)) with hv
  have huv : u * v = 1 := by rw [hu, hv, ← Real.exp_add]; simp
  have hu2 : 2 ≤ u := by
    have := Real.add_one_le_exp (Real.pi * |t| / 2)
    have : Real.pi ≤ Real.pi * |t| := le_mul_of_one_le_right Real.pi_pos.le ht
    linarith [Real.pi_gt_three]
  have hv0 : 0 < v := Real.exp_pos _
  have hvh : v ≤ 1 / 2 := by nlinarith
  have hcos : (u - v) / 2 ≤ ‖Complex.cos (Real.pi * s / 2)‖ := by
    have h := norm_cos_ge (Real.pi * s / 2)
    have him : (↑Real.pi * s / 2).im = -(Real.pi * t / 2) := by simp [hsim]; ring
    have habs : |-(Real.pi * t / 2)| = Real.pi * |t| / 2 := by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    rw [him, abs_exp_sub_exp_neg, habs] at h
    exact h
  -- `X (u - v) ≥ √|t|`
  have hsinh : |Real.sinh (Real.pi * t)| = (u ^ 2 - v ^ 2) / 2 := by
    rw [Real.sinh_eq, abs_div, abs_two, abs_exp_sub_exp_neg, abs_mul, abs_of_pos Real.pi_pos,
      hu, hv, sq, sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hsq := norm_Gamma_one_sub_sq htne
  rw [← hX, hsinh] at hsq
  have key1 : X ^ 2 * (u - v) ^ 2 * (u + v) = 2 * Real.pi * |t| * (u - v) := by
    have : X ^ 2 * (u ^ 2 - v ^ 2) = 2 * Real.pi * |t| := by linarith
    calc X ^ 2 * (u - v) ^ 2 * (u + v) = X ^ 2 * (u ^ 2 - v ^ 2) * (u - v) := by ring
      _ = _ := by rw [this]
  have h6 : u + v ≤ 2 * Real.pi * (u - v) := by nlinarith [Real.pi_gt_three]
  have key3 : |t| ≤ X ^ 2 * (u - v) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < u + v)
    rw [key1]
    nlinarith [mul_le_mul_of_nonneg_left h6 ht0.le]
  have hXuv : Real.sqrt |t| ≤ X * (u - v) := by
    have := Real.sqrt_le_sqrt key3
    rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (by linarith))] at this
  have hpow : |t| ^ (1 / 2 + δ) = Real.sqrt |t| * |t| ^ δ := by
    rw [Real.rpow_add ht0, Real.sqrt_eq_rpow]
  rw [hpow]
  calc 2 * P * Real.exp (-10) * (1 / 2) / Z * (Real.sqrt |t| * |t| ^ δ)
      ≤ 2 * P * Real.exp (-10) * (1 / 2) / Z * ((X * (u - v)) * |t| ^ δ) := by gcongr
    _ = 2 * P * (Real.exp (-10) * (X * |t| ^ δ)) * ((u - v) / 2) * (1 / Z) := by ring
    _ ≤ 2 * P * ‖Complex.Gamma s‖ * ‖Complex.cos (↑Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hGs (by positivity)) hcos
          (by linarith) (by positivity)) hzeta (by positivity) (by positivity)

theorem eq_zero_of_four_cpow_eq_one_of_prime_cpow_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {w : ℂ} (h4 : (4 : ℂ) ^ (-w) = 1) (hpw : (p : ℂ) ^ (-w) = 1) : w = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4 : Complex.log 4 = (Real.log 4 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  have hlogp : Complex.log p = (Real.log p : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; norm_num
  rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog4, Complex.exp_eq_one_iff] at h4
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero), hlogp,
    Complex.exp_eq_one_iff] at hpw
  obtain ⟨k, hk⟩ := h4
  obtain ⟨j, hj⟩ := hpw
  -- `k log p = j log 4`
  have hkj : (k : ℂ) * Real.log p = (j : ℂ) * Real.log 4 := by
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    apply mul_right_cancel₀ h2pi
    calc (k : ℂ) * Real.log p * (2 * Real.pi * I) = Real.log p * (k * (2 * Real.pi * I)) := by ring
      _ = Real.log p * (Real.log 4 * -w) := by rw [hk]
      _ = Real.log 4 * (Real.log p * -w) := by ring
      _ = Real.log 4 * (j * (2 * Real.pi * I)) := by rw [hj]
      _ = (j : ℂ) * Real.log 4 * (2 * Real.pi * I) := by ring
  have hkjR : (k : ℝ) * Real.log p = (j : ℝ) * Real.log 4 := by exact_mod_cast hkj
  have habs : (k.natAbs : ℝ) * Real.log p = (j.natAbs : ℝ) * Real.log 4 := by
    have := congrArg abs hkjR
    rw [abs_mul, abs_mul, abs_of_pos hlp, abs_of_pos hl4] at this
    simpa [Nat.cast_natAbs] using this
  have hpow : ((p ^ k.natAbs : ℕ) : ℝ) = ((4 ^ j.natAbs : ℕ) : ℝ) := by
    have h1 : Real.log ((p ^ k.natAbs : ℕ) : ℝ) = Real.log ((4 ^ j.natAbs : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow, Real.log_pow, habs]
    exact Real.log_injOn_pos (by simp [hp.pos]) (by simp) h1
  have hnat : p ^ k.natAbs = 4 ^ j.natAbs := by exact_mod_cast hpow
  have hj0 : j = 0 := by
    by_contra hj0
    have hjpos : 0 < j.natAbs := Int.natAbs_pos.mpr hj0
    have h2 : 2 ∣ p ^ k.natAbs := by
      rw [hnat]; exact dvd_pow (by norm_num : 2 ∣ 4) hjpos.ne'
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
    exact hp2 this.symm
  rw [hj0] at hj
  simp only [natCast_log, mul_neg, Int.cast_zero, zero_mul, neg_eq_zero, mul_eq_zero] at hj
  rcases hj with h | h
  · exact absurd h (by exact_mod_cast hlp.ne')
  · exact h


end AnalyticRankExpDecay.Shimura

end

end
