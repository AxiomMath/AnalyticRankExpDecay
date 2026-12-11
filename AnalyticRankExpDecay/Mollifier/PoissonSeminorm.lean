module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.QuadraticFourier

/-!
# The Poisson seminorm of a smooth compactly supported weight

For `F ∈ C_c^∞(ℝ)` the arithmetic Fourier transform `ℱ₂(F)` is a Schwartz function, hence so is
the quadratic Poisson transform `F̃(y) = (1+i)/2 ℱ₂(F)(y) + (1-i)/2 ℱ₂(F)(-y)`. Consequently the
set defining the Poisson seminorm `𝒜(F) = sup_{h ≤ 12, x} (1 + |x|)^16 |F̃^{(h)}(x)|`
(`poissonSeminorm`) is bounded above, and `𝒜` is a genuine supremum. Modulating a weight by
`e^{2πitη}` shifts its Fourier transform by `η`, which gives `𝒜(Φ e^{2πi·η}) ≪_Φ (1+|η|)^16`.

## Main results

* `coe_fourier_toSchwartzMap`: `ℱ₂(Φ)` is the Fourier transform of `Φ` as a Schwartz function.
* `le_poissonSeminorm`: `(1 + |x|)^16 |F̃^{(h)}(x)| ≤ 𝒜(F)` for `h ≤ 12`.
* `quadraticPoissonTransform_contDiff`: `F̃` is smooth.
* `scaled_iteratedDeriv_quadraticPoissonTransform_le`: at shell scale `R`, sixteen powers of
  decay absorb twelve derivatives: `R^k |F̃^{(k)}(R y)| ≤ 2^16 𝒜(F) R^{-4}`.
* `poissonSeminorm_modulated_le`: `𝒜(Φ(t) e^{2πitη}) ≪_Φ (1+|η|)^16`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

open MeasureTheory

open scoped FourierTransform SchwartzMap

namespace AnalyticRankExpDecay.Mollifier

/-! ### The Fourier transform of a smooth compactly supported weight -/

/-- For `Φ ∈ C_c^∞`, the arithmetic Fourier transform of `Φ` is the Fourier transform of `Φ`
viewed as a Schwartz function. -/
theorem coe_fourier_toSchwartzMap {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hc : HasCompactSupport Φ) :
    ((𝓕 (hc.toSchwartzMap hΦ) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = arithmeticFourier Φ := by
  funext y
  rw [SchwartzMap.fourier_coe, arithmeticFourier_eq_fourier]
  rfl

/-- Modulating by `e^{2πitη}` shifts the arithmetic Fourier transform by `η`. -/
theorem arithmeticFourier_modulated (Φ : ℝ → ℂ) (η y : ℝ) :
    arithmeticFourier (fun t : ℝ => Φ t * Complex.exp (2 * Real.pi * Complex.I * t * η)) y =
      arithmeticFourier Φ (y - η) := by
  unfold arithmeticFourier
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem contDiff_modulated {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Φ t * Complex.exp (2 * Real.pi * Complex.I * t * η)) := by
  apply hΦ.mul
  apply ((Complex.differentiable_exp.contDiff :
    ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff)).mul contDiff_const

/-- For `Φ ∈ C_c^∞` the weighted derivatives `(1 + |y|)^16 |ℱ₂(Φ)^{(n)}(y)|`, `n ≤ 12`, are
bounded. -/
theorem exists_weighted_iteratedDeriv_arithmeticFourier_le {Φ : ℝ → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ) :
    ∃ B > 0, ∀ n ≤ 12, ∀ y : ℝ,
      (1 + |y|) ^ (16 : ℕ) * ‖iteratedDeriv n (arithmeticFourier Φ) y‖ ≤ B := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 (hc.toSchwartzMap hΦ)
  have he : (G : ℝ → ℂ) = arithmeticFourier Φ := coe_fourier_toSchwartzMap hΦ hc
  let B := 2 ^ (16 : ℕ) * (Finset.Iic (16, 12)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro n hn y
  have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (16, 12)) le_rfl hn G y
  have hh' : (1 + |y|) ^ (16 : ℕ) * ‖iteratedDeriv n (arithmeticFourier Φ) y‖ ≤ B := by
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, he] using hh
  exact hh'.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))

/-- A weighted bound `(1 + |x|)^k ‖f x‖ ≤ B` survives a shift at the cost of `(1 + |η|)^k`. -/
theorem weighted_norm_comp_sub_le {f : ℝ → ℂ} {B : ℝ} {k : ℕ}
    (hb : ∀ x : ℝ, (1 + |x|) ^ k * ‖f x‖ ≤ B) (η y : ℝ) :
    (1 + |y|) ^ k * ‖f (y - η)‖ ≤ B * (1 + |η|) ^ k := by
  have hw : 1 + |y| ≤ (1 + |y - η|) * (1 + |η|) := by
    have hh := abs_add_le (y - η) η
    rw [sub_add_cancel] at hh
    nlinarith [abs_nonneg (y - η), abs_nonneg η, mul_nonneg (abs_nonneg (y - η)) (abs_nonneg η)]
  calc
    _ ≤ ((1 + |y - η|) * (1 + |η|)) ^ k * ‖f (y - η)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (norm_nonneg _)
    _ = ((1 + |y - η|) ^ k * ‖f (y - η)‖) * (1 + |η|) ^ k := by rw [mul_pow]; ring
    _ ≤ B * (1 + |η|) ^ k := mul_le_mul_of_nonneg_right (hb _) (by positivity)

/-! ### The Poisson seminorm is a supremum -/

/-- `F̃` as a Schwartz function. -/
noncomputable def quadraticPoissonSchwartz (F : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ((1 + Complex.I) / 2) • (𝓕 F) + ((1 - Complex.I) / 2) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (𝓕 F)

theorem quadraticPoissonSchwartz_apply (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadraticPoissonSchwartz F x = quadraticPoissonTransform F x := by
  rw [quadraticPoissonTransform_eq _ F.integrable, arithmeticFourier_eq_fourier,
    arithmeticFourier_eq_fourier]
  simp [quadraticPoissonSchwartz, SchwartzMap.fourier_coe]

/-- The set defining `poissonSeminorm F` is bounded above for `F ∈ C_c^∞`. -/
theorem bddAbove_poissonSeminorm {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) :
    BddAbove {a : ℝ | ∃ h : ℕ, h ≤ 12 ∧ ∃ x : ℝ,
      a = (1 + |x|) ^ 16 * ‖iteratedDeriv h (quadraticPoissonTransform F) x‖} := by
  let G := quadraticPoissonSchwartz (hc.toSchwartzMap hF)
  have he : (G : ℝ → ℂ) = quadraticPoissonTransform F :=
    funext (quadraticPoissonSchwartz_apply (hc.toSchwartzMap hF))
  refine ⟨2 ^ (16 : ℕ) * (Finset.Iic (16, 12)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) G, ?_⟩
  rintro r ⟨n, hn, x, rfl⟩
  have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (16, 12)) le_rfl hn G x
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, he] using hh

/-- `(1 + |x|)^16 |F̃^{(h)}(x)| ≤ 𝒜(F)` for `h ≤ 12`. -/
theorem le_poissonSeminorm {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    {n : ℕ} (hn : n ≤ 12) (x : ℝ) :
    (1 + |x|) ^ 16 * ‖iteratedDeriv n (quadraticPoissonTransform F) x‖ ≤ poissonSeminorm F :=
  le_csSup (bddAbove_poissonSeminorm hF hc) ⟨n, hn, x, rfl⟩

/-- `𝒜(F) ≥ 0`: the defining set consists of nonnegative numbers. -/
theorem poissonSeminorm_nonneg (F : ℝ → ℂ) : 0 ≤ poissonSeminorm F := by
  unfold poissonSeminorm
  apply Real.sSup_nonneg
  rintro a ⟨h, _, x, rfl⟩
  positivity

/-- `F̃` is smooth for `F ∈ C_c^∞`. -/
theorem quadraticPoissonTransform_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) : ContDiff ℝ (⊤ : ℕ∞) (quadraticPoissonTransform F) := by
  have he : (quadraticPoissonSchwartz (hc.toSchwartzMap hF) : ℝ → ℂ) =
      quadraticPoissonTransform F := funext (quadraticPoissonSchwartz_apply _)
  rw [← he]
  exact SchwartzMap.smooth _ _

/-- At shell scale, sixteen powers of decay absorb twelve derivatives:
`R^k |F̃^{(k)}(R y)| ≤ 2^16 𝒜(F) / R^4` when `R = 1` or `|y| ≥ 1/2`. -/
theorem scaled_iteratedDeriv_quadraticPoissonTransform_le {F : ℝ → ℂ} {R y : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (hR : 1 ≤ R) (hy : R = 1 ∨ 1 / 2 ≤ |y|) {k : ℕ} (hk : k ≤ 12) :
    R ^ k * ‖iteratedDeriv k (quadraticPoissonTransform F) (R * y)‖ ≤
      (2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F / R ^ (4 : ℕ) := by
  have hbound := le_poissonSeminorm hF hc hk (R * y)
  have hR0 : 0 < R := by linarith
  have hnorm : 0 ≤ ‖iteratedDeriv k (quadraticPoissonTransform F) (R * y)‖ := norm_nonneg _
  have hw : R ≤ 2 * (1 + |R * y|) := by
    rcases hy with hr | hy
    · subst R; simp only [one_mul]; nlinarith [abs_nonneg y]
    · rw [abs_mul, abs_of_pos hR0]
      nlinarith
  have hp : R ^ (16 : ℕ) ≤ (2 : ℝ) ^ (16 : ℕ) * (1 + |R * y|) ^ (16 : ℕ) := by
    calc
      _ ≤ (2 * (1 + |R * y|)) ^ (16 : ℕ) := pow_le_pow_left₀ hR0.le hw _
      _ = _ := mul_pow _ _ _
  have hkpow : R ^ (k + 4) ≤ R ^ (16 : ℕ) := pow_le_pow_right₀ hR (by omega)
  apply (le_div_iff₀ (by positivity : 0 < R ^ (4 : ℕ))).mpr
  calc
    _ = R ^ (k + 4) * ‖iteratedDeriv k (quadraticPoissonTransform F) (R * y)‖ := by
      rw [pow_add]; ring
    _ ≤ R ^ (16 : ℕ) * ‖iteratedDeriv k (quadraticPoissonTransform F) (R * y)‖ :=
      mul_le_mul_of_nonneg_right hkpow hnorm
    _ ≤ ((2 : ℝ) ^ (16 : ℕ) * (1 + |R * y|) ^ (16 : ℕ)) *
        ‖iteratedDeriv k (quadraticPoissonTransform F) (R * y)‖ :=
      mul_le_mul_of_nonneg_right hp hnorm
    _ ≤ (2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-! ### Modulated weights -/

/-- `𝒜(Φ(t) e^{2πitη}) ≪_Φ (1+|η|)^16`. -/
theorem poissonSeminorm_modulated_le {Φ : ℝ → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ) :
    ∃ C > 0, ∀ η : ℝ,
      poissonSeminorm (fun t : ℝ => Φ t * Complex.exp (2 * Real.pi * Complex.I * t * η)) ≤
        C * (1 + |η|) ^ 16 := by
  obtain ⟨B, hB, hb⟩ := exists_weighted_iteratedDeriv_arithmeticFourier_le hΦ hc
  let a : ℂ := (1 + Complex.I) / 2
  let b : ℂ := (1 - Complex.I) / 2
  refine ⟨(‖a‖ + ‖b‖ + 1) * B, by positivity, ?_⟩
  intro η
  apply csSup_le
  · exact ⟨_, 0, by omega, 0, rfl⟩
  rintro r ⟨n, hn, y, rfl⟩
  have hfourier : ContDiff ℝ n (arithmeticFourier Φ) := by
    rw [← coe_fourier_toSchwartzMap hΦ hc]
    exact SchwartzMap.smooth _ _
  have hp : ContDiff ℝ n (fun z => arithmeticFourier Φ (z - η)) :=
    hfourier.comp (contDiff_id.sub contDiff_const)
  have hm : ContDiff ℝ n (fun z => arithmeticFourier Φ (-z - η)) :=
    hfourier.comp (contDiff_id.neg.sub contDiff_const)
  have he : quadraticPoissonTransform
        (fun t : ℝ => Φ t * Complex.exp (2 * Real.pi * Complex.I * t * η)) =
      fun z => a * arithmeticFourier Φ (z - η) + b * arithmeticFourier Φ (-z - η) := by
    funext z
    have h := quadraticPoissonTransform_eq
      (fun t : ℝ => Φ t * Complex.exp (2 * Real.pi * Complex.I * t * η))
      ((hc.mul_right).toSchwartzMap (contDiff_modulated hΦ η)).integrable z
    simpa only [arithmeticFourier_modulated] using h
  rw [he, iteratedDeriv_fun_add (contDiff_const.mul hp).contDiffAt
    (contDiff_const.mul hm).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const]
  have hneg : iteratedDeriv n (fun z => arithmeticFourier Φ (-z - η)) y =
      (-1 : ℝ) ^ n • iteratedDeriv n (arithmeticFourier Φ) (-y - η) := by
    have hh := iteratedDeriv_comp_neg n (fun z => arithmeticFourier Φ (z - η)) y
    simpa only [iteratedDeriv_comp_sub_const] using hh
  rw [hneg]
  have hs : ‖(-1 : ℝ) ^ n • iteratedDeriv n (arithmeticFourier Φ) (-y - η)‖ =
      ‖iteratedDeriv n (arithmeticFourier Φ) (-y - η)‖ := by
    simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hplus := weighted_norm_comp_sub_le (hb n hn) η y
  have hminus := weighted_norm_comp_sub_le (hb n hn) η (-y)
  rw [abs_neg] at hminus
  calc
    _ ≤ (1 + |y|) ^ 16 * (‖a‖ * ‖iteratedDeriv n (arithmeticFourier Φ) (y - η)‖ +
        ‖b‖ * ‖iteratedDeriv n (arithmeticFourier Φ) (-y - η)‖) := by
      gcongr
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, hs])
    _ = ‖a‖ * ((1 + |y|) ^ 16 * ‖iteratedDeriv n (arithmeticFourier Φ) (y - η)‖) +
        ‖b‖ * ((1 + |y|) ^ 16 * ‖iteratedDeriv n (arithmeticFourier Φ) (-y - η)‖) := by ring
    _ ≤ ‖a‖ * (B * (1 + |η|) ^ 16) + ‖b‖ * (B * (1 + |η|) ^ 16) := by gcongr
    _ ≤ (‖a‖ + ‖b‖ + 1) * B * (1 + |η|) ^ 16 := by
      nlinarith [mul_nonneg hB.le (show 0 ≤ (1 + |η|) ^ 16 by positivity)]

end AnalyticRankExpDecay.Mollifier

end
