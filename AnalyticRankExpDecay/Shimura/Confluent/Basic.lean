module

public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.Shimura.Confluent.Continuation
import AnalyticRankExpDecay.Shimura.Confluent.Formula

/-!
# The confluent integral: Poisson summation, constant term and continuation

`confl n ξ y s = ∫ (x + iy)^{-s} (x - iy)^{-(s + n/2)} e(-ξx) dx` is the Fourier transform, at
frequency `ξ`, of the seed `x ↦ (x + iy)^{-s} (x - iy)^{-(s + n/2)}` of the half-integral weight
Eisenstein series, so it gives the Fourier coefficients of that series. The seed and its
derivative decay like `|x|^{-2 Re s - n/2}`, which gives Poisson summation over a lattice
`Hℤ`. At `ξ = 0` the convolution formula of `Confluent/Formula.lean` reduces to a Beta integral;
for `ξ ≠ 0` the continuation is `conflExt` of `Confluent/Continuation.lean`.

## Main results

* `AnalyticRankExpDecay.Shimura.hasSum_poisson`: Poisson summation (the Lipschitz formula) for the seed.
* `AnalyticRankExpDecay.Shimura.confl_zero`: the closed form
  `confl n 0 y s = 2^{2-2s-n/2} π e^{πin/4} Γ(2s+n/2-1) / (Γ(s) Γ(s+n/2)) y^{1-2s-n/2}`.
* `AnalyticRankExpDecay.Shimura.confl_continuation`: for `ξ ≠ 0`, an entire continuation in `s`, continuous
  in `y`, bounded on vertical strips by `B e^{|s|^A} (|ξ| + |ξ|⁻¹)^A (y + y⁻¹)^A e^{-π|ξ|y}`.

## References

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982), 269–302,
  §1.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, Cambridge, 1997 (Whittaker functions of weight `k`).
* NIST Digital Library of Mathematical Functions, https://dlmf.nist.gov, §§13.4, 13.14.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open MeasureTheory Set Filter AnalyticRankExpDecay.Shimura.Confluent

open scoped FourierTransform

private theorem norm_add_mul_I_eq (x y : ℝ) : ‖(x : ℂ) - y * I‖ = ‖(x : ℂ) + y * I‖ := by
  have h1 := sq_norm_add_mul_I x y
  have h2 := sq_norm_sub_mul_I x y
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h2.trans h1.symm)

/-- The bound `‖(x+iy)^{-α} (x-iy)^{-β}‖ ≤ C (1 + x²)^{-(Re α + Re β)/2}`. -/
private theorem norm_seed_le {α β : ℂ} (hσ : 0 ≤ α.re + β.re) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖((x : ℂ) + y * I) ^ (-α) * ((x : ℂ) - y * I) ^ (-β)‖ ≤
      Real.exp (Real.pi * |α.im|) * Real.exp (Real.pi * |β.im|) *
        min 1 y ^ (-(α.re + β.re)) * (1 + ‖x‖ ^ 2) ^ (-(α.re + β.re) / 2) := by
  have hz : (x : ℂ) + y * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hz' : (x : ℂ) - y * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hm : 0 < min 1 y := lt_min one_pos hy
  rw [norm_mul]
  have h1 := norm_cpow_neg_le hz α
  have h2 := norm_cpow_neg_le hz' β
  rw [norm_add_mul_I_eq] at h2
  set ρ := ‖(x : ℂ) + y * I‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  have hlow := norm_ge_of_sq hy (sq_norm_add_mul_I x y)
  have h3 := rpow_neg_le_of_ge hm (by positivity) hlow hσ
  have h4 : ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (-(α.re + β.re)) =
      (1 + ‖x‖ ^ 2) ^ (-(α.re + β.re) / 2) := by
    rw [← Real.rpow_mul (by positivity)]; ring_nf
  rw [h4] at h3
  have h5 : ρ ^ (-α.re) * ρ ^ (-β.re) = ρ ^ (-(α.re + β.re)) := by
    rw [← Real.rpow_add hρ]; ring_nf
  calc ‖((x : ℂ) + y * I) ^ (-α)‖ * ‖((x : ℂ) - y * I) ^ (-β)‖
      ≤ (ρ ^ (-α.re) * Real.exp (Real.pi * |α.im|)) * (ρ ^ (-β.re) * Real.exp (Real.pi * |β.im|)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Real.exp (Real.pi * |α.im|) * Real.exp (Real.pi * |β.im|) * ρ ^ (-(α.re + β.re)) := by
        rw [← h5]; ring
    _ ≤ _ := by rw [mul_assoc _ (min 1 y ^ _)]; gcongr

private theorem continuous_seed {α β : ℂ} {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => ((x : ℂ) + y * I) ^ (-α) * ((x : ℂ) - y * I) ^ (-β)) := by
  refine Continuous.mul ?_ ?_
  · refine Continuous.cpow (by fun_prop) continuous_const (fun x => ?_)
    rw [mem_slitPlane_iff]; right; simp [hy.ne']
  · refine Continuous.cpow (by fun_prop) continuous_const (fun x => ?_)
    rw [mem_slitPlane_iff]; right; simp [hy.ne']

private theorem rpow_mul_exp_le {x c A : ℝ} (hx : 1 ≤ x) (hc : 0 < c) :
    x ^ A * Real.exp (-(c * x)) ≤
      ((⌈A⌉₊ + 2).factorial / c ^ (⌈A⌉₊ + 2)) * x ^ (-2 : ℝ) := by
  set k := ⌈A⌉₊ + 2
  have hx0 : 0 < x := by linarith
  have hAk : A + 2 ≤ (k : ℝ) := by
    have := Nat.le_ceil A; push_cast [k]; linarith
  have h1 : x ^ A = x ^ (A + 2) * x ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h2 : x ^ (A + 2) ≤ x ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx hAk
  have h3 : (c * x) ^ k / k.factorial ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) (by positivity) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hck : 0 < c ^ k := pow_pos hc k
  have h4 : x ^ k * Real.exp (-(c * x)) ≤ k.factorial / c ^ k := by
    rw [Real.exp_neg, mul_pow, div_le_iff₀ hfac] at *
    rw [le_div_iff₀ hck]
    have he := Real.exp_pos (c * x)
    calc x ^ k * (Real.exp (c * x))⁻¹ * c ^ k = (c ^ k * x ^ k) * (Real.exp (c * x))⁻¹ := by ring
      _ ≤ (Real.exp (c * x) * k.factorial) * (Real.exp (c * x))⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr he.le)
      _ = k.factorial := by field_simp
  have h5 : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx0.le _
  calc x ^ A * Real.exp (-(c * x)) = (x ^ (A + 2) * Real.exp (-(c * x))) * x ^ (-2 : ℝ) := by
        rw [h1]; ring
    _ ≤ (x ^ k * Real.exp (-(c * x))) * x ^ (-2 : ℝ) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5

/-- **Poisson summation** for the seed with period `H > 0`:
`∑_m (x + mH + iy)^{-s} (x + mH - iy)^{-(s+n/2)} = H⁻¹ ∑_ℓ confl n (ℓ/H) y s e(ℓx/H)`. -/
theorem hasSum_poisson {n : ℤ} (hn : 1 ≤ n) {s : ℂ} (hs : 2 < s.re) {H : ℝ} (hH : 0 < H)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun ℓ : ℤ => (H : ℂ)⁻¹ * confl n (ℓ / H) y s *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * x / H))
      (∑' m : ℤ, (((x + m * H : ℝ) : ℂ) + y * Complex.I) ^ (-s) *
        (((x + m * H : ℝ) : ℂ) - y * Complex.I) ^ (-(s + n / 2))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set f : ℝ → ℂ := fun x : ℝ => ((x : ℂ) + y * I) ^ (-s) * ((x : ℂ) - y * I) ^ (-(s + n / 2))
    with hf
  set g : ℝ → ℂ := fun u => f (H * u) with hg
  set σ := s.re + (s + n / 2 : ℂ).re with hσdef
  have hσ : 1 < σ := by simp [σ]; linarith
  have hfc : Continuous f := continuous_seed hy
  have hgc : Continuous g := hfc.comp (continuous_const.mul continuous_id)
  -- decay of `g`
  set E := Real.exp (Real.pi * |s.im|) * Real.exp (Real.pi * |(s + n / 2 : ℂ).im|) *
    min 1 y ^ (-σ)
  have hfb : ∀ x : ℝ, x ≠ 0 → ‖f x‖ ≤ E * |x| ^ (-σ) := by
    intro x hx
    refine (norm_seed_le (by linarith) hy x).trans ?_
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : (1 + ‖x‖ ^ 2) ^ (-σ / 2) ≤ (‖x‖ ^ 2) ^ (-σ / 2) :=
      Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
    have h2 : (‖x‖ ^ 2) ^ (-σ / 2) = |x| ^ (-σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Real.norm_eq_abs]; ring_nf
    rw [h2] at h1
    have hE : 0 ≤ E := by positivity
    calc _ = E * (1 + ‖x‖ ^ 2) ^ (-σ / 2) := by simp only [E]; rw [hσdef]
      _ ≤ E * |x| ^ (-σ) := mul_le_mul_of_nonneg_left h1 hE
  have hgO : g =O[cocompact ℝ] (fun u : ℝ => |u| ^ (-σ)) := by
    refine Asymptotics.IsBigO.of_bound (E * H ^ (-σ)) ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with u hu
    have hu0 : u ≠ 0 := hu
    have hHu : H * u ≠ 0 := mul_ne_zero hH.ne' hu0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine (hfb _ hHu).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hH, Real.mul_rpow hH.le (abs_nonneg _)]; ring
  -- the Fourier transform of `g`
  have hF : ∀ ξ : ℝ, 𝓕 g ξ = (H : ℂ)⁻¹ * confl n (ξ / H) y s := by
    intro ξ
    rw [Real.fourier_real_eq]
    set h : ℝ → ℂ := fun w => Real.fourierChar (-(w * (ξ / H))) • f w with hh
    have h1 : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • g v) = fun v => h (H * v) := by
      funext v; simp only [hh, hg]; congr 3; field_simp
    rw [h1, Measure.integral_comp_mul_left h H, abs_inv, abs_of_pos hH, confl, real_smul]
    push_cast
    congr 1
    congr 1; funext w
    simp only [hh, hf, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm]; congr 2; push_cast; ring
  -- summability of the Fourier coefficients
  obtain ⟨A, B, hA, hB⟩ := exists_norm_conflExt_le n |s.re|
  set Y := y + y⁻¹
  set c := Real.pi * y / H with hc
  have hc0 : 0 < c := by positivity
  set k := ⌈A⌉₊ + 2
  set C := H⁻¹ * (B * Real.exp (‖s‖ ^ A) * (H⁻¹ + H) ^ A * Y ^ A) *
    (k.factorial / c ^ k) with hC
  have hbd : ∀ m : ℤ, m ≠ 0 → ‖(H : ℂ)⁻¹ * confl n (m / H) y s‖ ≤ C * |(m : ℝ)| ^ (-2 : ℝ) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have ht : (m : ℝ) / H ≠ 0 := div_ne_zero (by exact_mod_cast hm) hH.ne'
    rw [← conflExt_eq hn ht hy hs, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hH.le]
    have h1 := hB _ y s ht hy le_rfl
    have habs : |(m : ℝ) / H| = |(m : ℝ)| / H := by rw [abs_div, abs_of_pos hH]
    have hX : |(m : ℝ) / H| + |(m : ℝ) / H|⁻¹ ≤ (H⁻¹ + H) * |(m : ℝ)| := by
      rw [habs]
      have : (|(m : ℝ)| / H)⁻¹ ≤ H * |(m : ℝ)| := by
        rw [inv_div]
        calc H / |(m : ℝ)| ≤ H := div_le_self hH.le hm1
          _ ≤ H * |(m : ℝ)| := le_mul_of_one_le_right hH.le hm1
      calc |(m : ℝ)| / H + (|(m : ℝ)| / H)⁻¹ ≤ |(m : ℝ)| / H + H * |(m : ℝ)| := by linarith
        _ = _ := by ring
    have hXA : (|(m : ℝ) / H| + |(m : ℝ) / H|⁻¹) ^ A ≤ (H⁻¹ + H) ^ A * |(m : ℝ)| ^ A := by
      rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) hX hA
    have hexp : Real.exp (-(Real.pi * |(m : ℝ) / H| * y)) = Real.exp (-(c * |(m : ℝ)|)) := by
      rw [habs, hc]; congr 1; ring
    rw [hexp] at h1
    have h2 := rpow_mul_exp_le (A := A) hm1 hc0
    have hB0 : 0 ≤ B * Real.exp (‖s‖ ^ A) := by
      have := (norm_nonneg _).trans h1
      have hpos : 0 < (|(m : ℝ) / H| + |(m : ℝ) / H|⁻¹) ^ A * Y ^ A *
          Real.exp (-(c * |(m : ℝ)|)) := by positivity
      nlinarith [Real.exp_pos (‖s‖ ^ A)]
    calc H⁻¹ * ‖conflExt n (m / H) y s‖
        ≤ H⁻¹ * (B * Real.exp (‖s‖ ^ A) * ((H⁻¹ + H) ^ A * |(m : ℝ)| ^ A) * Y ^ A *
          Real.exp (-(c * |(m : ℝ)|))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          gcongr
      _ = H⁻¹ * (B * Real.exp (‖s‖ ^ A) * (H⁻¹ + H) ^ A * Y ^ A) *
          (|(m : ℝ)| ^ A * Real.exp (-(c * |(m : ℝ)|))) := by ring
      _ ≤ H⁻¹ * (B * Real.exp (‖s‖ ^ A) * (H⁻¹ + H) ^ A * Y ^ A) *
          ((k.factorial / c ^ k) * |(m : ℝ)| ^ (-2 : ℝ)) := by gcongr
      _ = C * |(m : ℝ)| ^ (-2 : ℝ) := by rw [hC]; ring
  have hsum2 : Summable (fun m : ℤ => C * |(m : ℝ)| ^ (-2 : ℝ)) :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left C
  have hev : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  have hFsum : Summable (fun m : ℤ => 𝓕 g m) := by
    refine hsum2.of_norm_bounded_eventually ?_
    filter_upwards [hev] with m hm
    rw [hF]; exact hbd m hm
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgc hσ hgO hFsum (x / H)
  set term : ℤ → ℂ := fun ℓ => (H : ℂ)⁻¹ * confl n (ℓ / H) y s *
    Complex.exp (2 * Real.pi * Complex.I * ℓ * x / H) with hterm
  have hterm_eq : ∀ ℓ : ℤ, 𝓕 g ℓ * fourier ℓ ((x / H : ℝ) : UnitAddCircle) = term ℓ := by
    intro ℓ
    rw [hF, fourier_coe_apply, hterm]
    congr 2; push_cast; ring
  have htsum : Summable term := by
    refine hsum2.of_norm_bounded_eventually ?_
    filter_upwards [hev] with m hm
    rw [hterm, norm_mul]
    have : ‖Complex.exp (2 * Real.pi * Complex.I * m * x / H)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, mul_one]; exact hbd m hm
  have hlhs : ∀ m : ℤ, g (x / H + m) = (((x + m * H : ℝ) : ℂ) + y * Complex.I) ^ (-s) *
      (((x + m * H : ℝ) : ℂ) - y * Complex.I) ^ (-(s + n / 2)) := by
    intro m
    simp only [hg, hf]
    have : H * (x / H + m) = x + m * H := by field_simp
    rw [this]
  have := htsum.hasSum
  rwa [← tsum_congr hterm_eq, ← key, tsum_congr hlhs] at this

/-- **The constant term**: `confl n 0 y s = 2^{2-2s-n/2} π e^{πin/4} Γ(2s+n/2-1) / (Γ(s) Γ(s+n/2))
y^{1-2s-n/2}`. -/
theorem confl_zero {n : ℤ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 2 < s.re) :
    confl n 0 y s =
      (2 : ℂ) ^ (2 - 2 * s - n / 2) * Real.pi * Complex.exp (Real.pi * Complex.I * n / 4) *
        Complex.Gamma (2 * s + n / 2 - 1) * (Complex.Gamma s * Complex.Gamma (s + n / 2))⁻¹ *
          (y : ℂ) ^ (1 - 2 * s - n / 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 1 < s.re := by linarith
  have hβ : 1 < (s + n / 2 : ℂ).re := by simp; linarith
  set w : ℂ := s + (s + n / 2) - 1 with hw
  have hσ : 0 < w.re := by simp [w]; linarith
  have hy2 : (0 : ℝ) < 2 * y := by linarith
  rw [confl, seed_fourier_formula hα hβ hy 0]
  have h0 :
      (fun t : ℝ => gammaKernel y (s + n / 2) t * gammaKernel y s (t + 2 * Real.pi * (0 : ℝ))) =
      fun t : ℝ => gammaKernel y (s + n / 2) t * gammaKernel y s (t + 0) := by
    funext t; congr 2; ring
  rw [h0, integral_gammaKernel_mul_gammaKernel_add (s + n / 2) s le_rfl]
  have hK : kerIntegral (s + n / 2) s 0 (2 * y) =
      (1 / ((2 * y : ℝ) : ℂ)) ^ w * Gamma w := by
    rw [kerIntegral, ← Complex.integral_cpow_mul_exp_neg_mul_Ioi hσ hy2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [kerInt, ofReal_zero, add_zero]
    rw [← cpow_add _ _ ht0]
    congr 2; rw [hw]; ring
  rw [hK]
  have hinvpow : ∀ x : ℝ, 0 < x → ((x⁻¹ : ℝ) : ℂ) ^ w = (x : ℂ) ^ (-w) := by
    intro x hx
    rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
      cpow_neg]
  have e5 : (1 / ((2 * y : ℝ) : ℂ)) ^ w = (2 : ℂ) ^ (-w) * (y : ℂ) ^ (-w) := by
    have : (1 / ((2 * y : ℝ) : ℂ)) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this, mul_cpow_ofReal_nonneg (by norm_num) (inv_nonneg.mpr hy.le), hinvpow 2 two_pos,
      hinvpow y hy]
    norm_num
  have e1 : (2 : ℂ) ^ (2 - 2 * s - n / 2) = 2 * (2 : ℂ) ^ (-w) := by
    rw [show (2 - 2 * s - n / 2 : ℂ) = 1 + -w by rw [hw]; ring, cpow_add _ _ two_ne_zero, cpow_one]
  have e2 : (y : ℂ) ^ (1 - 2 * s - n / 2) = (y : ℂ) ^ (-w) := by congr 1; rw [hw]; ring
  have e3 : Gamma (2 * s + n / 2 - 1) = Gamma w := by congr 1; rw [hw]; ring
  have e4 : Complex.exp (Real.pi * Complex.I * n / 4) = cexp ((n / 2 : ℂ) * (Real.pi / 2 * I)) := by
    congr 1; ring
  have e6 : s + n / 2 - s = (n / 2 : ℂ) := by ring
  rw [e1, e2, e3, e4, e5, e6]
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  rw [mul_inv]
  ring

/-- **The non-constant terms**: an entire continuation in `s` for `ξ ≠ 0`, continuous in `y`, with
the bound `B e^{|s|^A} (|ξ| + |ξ|⁻¹)^A (y + y⁻¹)^A e^{-π|ξ|y}` on every vertical strip. -/
theorem confl_continuation {n : ℤ} (hn : 1 ≤ n) :
    ∃ Cf : ℝ → ℝ → ℂ → ℂ,
      (∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y)) ∧
      (∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → 2 < s.re → Cf ξ y s = confl n ξ y s) ∧
      (∀ ξ : ℝ, ∀ s : ℂ, ξ ≠ 0 → ContinuousOn (fun y => Cf ξ y s) (Set.Ioi 0)) ∧
      (∀ T : ℝ, ∃ A B : ℝ, ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
        ‖Cf ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
          Real.exp (-(Real.pi * |ξ| * y))) :=
  ⟨conflExt n, fun _ _ hξ hy => differentiable_conflExt n hξ hy,
    fun _ _ _ hξ hy hs => conflExt_eq hn hξ hy hs, fun _ s hξ => continuousOn_conflExt n hξ s,
    fun T => by obtain ⟨A, B, -, h⟩ := exists_norm_conflExt_le n T; exact ⟨A, B, h⟩⟩


end AnalyticRankExpDecay.Shimura

end

end
