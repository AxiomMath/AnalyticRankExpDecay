module

public import AnalyticRankExpDecay.Shimura.Eisenstein.CuspCoset

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

import AnalyticRankExpDecay.Shimura.Confluent.Basic
import Mathlib.Tactic.Lemma

/-!
# The Fourier expansion of the Eisenstein series at a cusp

For `Re s > 2`,

`E_σ(z, s) = ψ_σ(0,1) y^s [(0,1) is a row] + ∑_{ℓ ∈ ℤ} Z_σ(ℓ, s) y^s confl(n, ℓ/H, y, s) e(ℓx/H)`.

Starting from the row expansion `eisCusp_eq_tsum`, group the rows with `c' ≥ 1` by `c'` and by
`d' = r + mHc'` with `0 ≤ r < Hc'` (the multiplier is periodic, `psiCusp_periodic`); then
`seed(c'z + d') = c'^{-(2s+n/2)} seed(z + d'/c')`, Poisson summation in `m` (`hasSum_poisson`,
period `H`) produces `confl`, and the sums are exchanged by absolute convergence
(`|K_σ(ℓ, c)| ≤ c` and the decay of `confl` in `ℓ`).

## Main results

* `eisCusp_fourier`: the Fourier expansion above.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 3.
* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura

variable {N : ℕ} {n : ℤ}

/-- The Poisson kernel `(u + iy)^{-s} (u - iy)^{-(s + n/2)}`. -/
private def pk (n : ℤ) (s : ℂ) (y u : ℝ) : ℂ :=
  ((u : ℂ) + y * Complex.I) ^ (-s) * ((u : ℂ) - y * Complex.I) ^ (-(s + n / 2))

private lemma seed_eq_of_pos (n : ℤ) (s : ℂ) (z : ℍ) {c : ℕ} (hc : 0 < c) (d : ℤ) :
    seed n s z ((c : ℤ), d) =
      ((c : ℂ)) ^ (-(2 * s + n / 2)) * ((z.im : ℂ)) ^ s * pk n s z.im (z.re + d / c) := by
  unfold pk
  set w : ℂ := ((z.re + d / c : ℝ) : ℂ) + z.im * Complex.I with hw
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hwim : w.im = z.im := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [hwim] at this
    exact z.im_pos.ne' (by simpa using this)
  have hwarg : w.arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff, hwim] at h
    exact z.im_pos.ne' h.2
  have hconj : starRingEnd ℂ w = ((z.re + d / c : ℝ) : ℂ) - z.im * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have hcw : ((c : ℤ) : ℂ) * (z : ℂ) + ((d : ℤ) : ℂ) = ((c : ℝ) : ℂ) * w := by
    apply Complex.ext <;> simp [hw]; field_simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcw0 : ((c : ℝ) : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hcR.ne') hw0
  have hnormSq : Complex.normSq (((c : ℝ) : ℂ) * w) = (c : ℝ) ^ 2 * ‖w‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]; ring
  have ht : 0 < z.im / ((c : ℝ) ^ 2 * ‖w‖ ^ 2) := by have := z.im_pos; positivity
  have hlogt : Real.log (z.im / ((c : ℝ) ^ 2 * ‖w‖ ^ 2)) =
      Real.log z.im - 2 * Real.log c - 2 * Real.log ‖w‖ := by
    rw [Real.log_div z.im_pos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hkey : Complex.log w + starRingEnd ℂ (Complex.log w) = 2 * (Real.log ‖w‖ : ℂ) := by
    rw [Complex.add_conj, Complex.log_re]
    push_cast; ring
  unfold seed imRow
  dsimp only
  rw [hcw, hnormSq, Complex.cpow_def_of_ne_zero hcw0, ← Complex.exp_conj, ← Complex.exp_int_mul,
    Complex.log_ofReal_mul hcR hw0,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le, hlogt,
    ← hconj, Complex.cpow_def_of_ne_zero hw0,
    Complex.cpow_def_of_ne_zero (by simpa using hw0 : starRingEnd ℂ w ≠ 0),
    Complex.log_conj w hwarg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hcR.ne' : (c : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast z.im_pos.ne' : ((z.im : ℝ) : ℂ) ≠ 0),
    ← Complex.ofReal_log z.im_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hcR.le,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  push_cast
  linear_combination s * hkey

private lemma norm_seed (n : ℤ) (s : ℂ) (z : ℍ) {p : ℤ × ℤ}
    (hp : ((p.1 : ℂ) * (z : ℂ) + p.2) ≠ 0) :
    ‖seed n s z p‖ = z.im ^ s.re * ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ (-(2 * s.re + n / 2)) := by
  set u : ℂ := (p.1 : ℂ) * (z : ℂ) + p.2 with hu
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hp
  have ht : 0 < imRow p z := by
    unfold imRow
    rw [← hu]
    exact div_pos z.im_pos (Complex.normSq_pos.mpr hp)
  unfold seed
  rw [← hu, norm_mul, norm_zpow, Complex.norm_conj,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  unfold imRow
  rw [← hu, Complex.normSq_eq_norm_sq, Real.div_rpow z.im_pos.le (by positivity),
    ← Real.rpow_intCast, ← Real.rpow_mul hun.le, ← Real.rpow_natCast, ← Real.rpow_mul hun.le,
    div_eq_mul_inv (z.im ^ s.re), ← Real.rpow_neg hun.le, mul_left_comm, ← Real.rpow_add hun]
  congr 2
  push_cast
  ring

private lemma mem_rowsPos_add_iff (σ : SL(2, ℤ)) (c d m : ℤ) :
    (c, d + m * ((cuspPeriod N : ℤ) * c)) ∈ rowsPos N σ ↔ (c, d) ∈ rowsPos N σ := by
  unfold rowsPos rowInv
  simp only [Set.mem_ofPred_eq]
  have h1 : (0 < c ∨ (c = 0 ∧ 0 < d + m * ((cuspPeriod N : ℤ) * c))) ↔
      (0 < c ∨ (c = 0 ∧ 0 < d)) := by
    constructor <;> rintro (h | ⟨rfl, h⟩) <;> simp_all
  have h2 : IsCoprime c (d + m * ((cuspPeriod N : ℤ) * c)) ↔ IsCoprime c d := by
    rw [show d + m * ((cuspPeriod N : ℤ) * c) = d + c * (m * cuspPeriod N) by ring]
    exact IsCoprime.add_mul_left_right_iff
  have h3 : ((N : ℤ) ∣ c * σ 1 1 - (d + m * ((cuspPeriod N : ℤ) * c)) * σ 1 0) ↔
      ((N : ℤ) ∣ c * σ 1 1 - d * σ 1 0) := by
    rw [show c * σ 1 1 - (d + m * ((cuspPeriod N : ℤ) * c)) * σ 1 0 =
      (c * σ 1 1 - d * σ 1 0) + N * (-(64 * m * c * σ 1 0)) by unfold cuspPeriod; push_cast; ring]
    exact dvd_add_left (dvd_mul_right _ _)
  rw [h1, h2, h3]

private lemma psiCusp_add_nat (hN : 4 ∣ N) (hN0 : 0 < N) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1) {c d : ℤ} (hc : 0 < c) (hp : (c, d) ∈ rowsPos N σ) (k : ℕ) :
    psiCusp n σ (c, d + k * ((cuspPeriod N : ℤ) * c)) = psiCusp n σ (c, d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (c, d + k * ((cuspPeriod N : ℤ) * c)) ∈ rowsPos N σ :=
      (mem_rowsPos_add_iff σ c d k).2 hp
    rw [show d + ((k + 1 : ℕ) : ℤ) * ((cuspPeriod N : ℤ) * c) =
      (d + k * ((cuspPeriod N : ℤ) * c)) + (cuspPeriod N : ℤ) * c by push_cast; ring,
      (psiCusp_periodic hN hN0 hσ hc hk).2, ih]

private lemma psiCusp_add_int (hN : 4 ∣ N) (hN0 : 0 < N) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1) {c d : ℤ} (hc : 0 < c) (hp : (c, d) ∈ rowsPos N σ) (m : ℤ) :
    psiCusp n σ (c, d + m * ((cuspPeriod N : ℤ) * c)) = psiCusp n σ (c, d) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact psiCusp_add_nat hN hN0 hσ hc hp k
  · have hk : (c, d + -(k : ℤ) * ((cuspPeriod N : ℤ) * c)) ∈ rowsPos N σ :=
      (mem_rowsPos_add_iff σ c d _).2 hp
    have := psiCusp_add_nat (n := n) hN hN0 hσ hc hk k
    rw [show d + -(k : ℤ) * ((cuspPeriod N : ℤ) * c) + k * ((cuspPeriod N : ℤ) * c) = d by ring]
      at this
    exact this.symm

private lemma eq_one_of_mem_rowsPos_zero {σ : SL(2, ℤ)} {d : ℤ}
    (h : ((0 : ℤ), d) ∈ rowsPos N σ) : d = 1 := by
  obtain ⟨h1, h2, -⟩ := h
  have hd : 0 < d := by
    rcases h1 with h | h
    · exact absurd h (lt_irrefl 0)
    · exact h.2
  rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp h2) with h | h <;> omega

private lemma not_mem_rowsPos_of_neg {σ : SL(2, ℤ)} {c d : ℤ} (hc : c < 0) :
    (c, d) ∉ rowsPos N σ := by
  rintro ⟨h1, -⟩
  rcases h1 with h | ⟨h, -⟩ <;> omega

private lemma ne_zero_of_mem_rowsPos {σ : SL(2, ℤ)} {p : ℤ × ℤ} (hp : p ∈ rowsPos N σ) (z : ℍ) :
    (p.1 : ℂ) * (z : ℂ) + p.2 ≠ 0 := by
  intro h
  obtain ⟨-, h2, -⟩ := hp
  have him : (p.1 : ℝ) * z.im = 0 := by
    have := congrArg Complex.im h
    simpa using this
  have hc : p.1 = 0 := by
    rcases mul_eq_zero.mp him with h' | h'
    · exact_mod_cast h'
    · exact absurd h' z.im_pos.ne'
  have hd : p.2 = 0 := by
    have := congrArg Complex.re h
    simp only [hc, Int.cast_zero, zero_mul, zero_add, intCast_re, zero_re, Int.cast_eq_zero] at this
    exact_mod_cast this
  rw [hc, hd] at h2
  exact not_isCoprime_zero_zero h2

private lemma summable_rowsTerm (hN : 4 ∣ N) (hn : 1 ≤ n) (σ : SL(2, ℤ)) {s : ℂ}
    (hs : 2 < s.re) (z : ℍ) :
    Summable ((rowsPos N σ).indicator (fun p => psiCusp n σ p * seed n s z p)) := by
  set k : ℝ := 2 * s.re + n / 2 with hk_def
  have hk : 2 < k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hk_def]; linarith
  have hsum := (EisensteinSeries.summable_one_div_norm_rpow hk).comp_injective
    (finTwoArrowEquiv ℤ).symm.injective
  refine Summable.of_norm_bounded (hsum.mul_left (z.im ^ s.re * EisensteinSeries.r z ^ (-k)))
    (fun p => ?_)
  have hnn : 0 ≤ z.im ^ s.re * EisensteinSeries.r z ^ (-k) *
      (fun x : Fin 2 → ℤ => ‖x‖ ^ (-k)) ((finTwoArrowEquiv ℤ).symm p) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
      (Real.rpow_nonneg (EisensteinSeries.r_pos z).le _)) (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hp : p ∈ rowsPos N σ
  · rw [Set.indicator_of_mem hp, norm_mul, norm_psiCusp hN hp, one_mul,
      norm_seed n s z (ne_zero_of_mem_rowsPos hp z)]
    have hb := EisensteinSeries.summand_bound z (by linarith : 0 ≤ k) ((finTwoArrowEquiv ℤ).symm p)
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    simp only [Function.comp, finTwoArrowEquiv_symm_apply]
    rw [← hk_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg z.im_pos.le _)
  · rw [Set.indicator_of_notMem hp, norm_zero]
    exact hnn

private lemma summable_norm_confl (hn : 1 ≤ n) {s : ℂ} (hs : 2 < s.re) {H : ℝ} (hH : 0 < H)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun ℓ : ℤ => ‖confl n (ℓ / H) y s‖) := by
  obtain ⟨Cf, -, hCf, -, hB⟩ := confl_continuation hn
  obtain ⟨A, B, hAB⟩ := hB |s.re|
  set k : ℕ := ⌈|A|⌉₊
  set M : ℝ := H⁻¹ + H with hM
  set a : ℝ := Real.pi * y / H with ha_def
  have ha : 0 < a := div_pos (mul_pos Real.pi_pos hy) hH
  have hpe : Summable (fun ℓ : ℤ => |(ℓ : ℝ)| ^ k * Real.exp (-a * |(ℓ : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul k ha
  have hg : Summable (fun ℓ : ℤ => (|(ℓ : ℝ) / H| + |(ℓ : ℝ) / H|⁻¹) ^ A *
      Real.exp (-(Real.pi * |(ℓ : ℝ) / H| * y))) := by
    refine Summable.of_norm_bounded_eventually (hpe.mul_left (M ^ k)) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with ℓ hℓ
    have ht : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hℓ
    have hu : |(ℓ : ℝ) / H| = |(ℓ : ℝ)| / H := by rw [abs_div, abs_of_pos hH]
    rw [hu]
    set t := |(ℓ : ℝ)|
    have htpos : 0 < t := by linarith
    have hu0 : 0 < t / H := div_pos htpos hH
    have hb1 : 1 ≤ t / H + (t / H)⁻¹ := by
      by_cases h1 : 1 ≤ t / H
      · linarith [inv_pos.mpr hu0]
      · have : 1 ≤ (t / H)⁻¹ := (one_le_inv₀ hu0).mpr (by linarith)
        linarith
    have hbM : t / H + (t / H)⁻¹ ≤ M * t := by
      rw [inv_div]
      have : H / t ≤ H * t := by
        rw [div_le_iff₀ htpos]
        have h1 := le_mul_of_one_le_right hH.le ht
        have h2 := le_mul_of_one_le_right (mul_pos hH htpos).le ht
        linarith
      rw [hM, add_mul, div_eq_inv_mul]
      linarith
    have hpow : (t / H + (t / H)⁻¹) ^ A ≤ (M * t) ^ k := by
      calc (t / H + (t / H)⁻¹) ^ A ≤ (t / H + (t / H)⁻¹) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (le_trans (le_abs_self A) (Nat.le_ceil _))
        _ = (t / H + (t / H)⁻¹) ^ k := Real.rpow_natCast _ _
        _ ≤ (M * t) ^ k := pow_le_pow_left₀ (by linarith) hbM k
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    rw [show -(Real.pi * (t / H) * y) = -a * t by rw [ha_def]; ring]
    calc _ ≤ (M * t) ^ k * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = _ := by rw [mul_pow]; ring
  refine Summable.of_norm_bounded_eventually
    (hg.mul_left (B * Real.exp (‖s‖ ^ A) * (y + y⁻¹) ^ A)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with ℓ hℓ
  have hℓ0 : (ℓ : ℝ) / H ≠ 0 := div_ne_zero (by exact_mod_cast hℓ) hH.ne'
  rw [norm_norm, ← hCf _ _ _ hℓ0 hy hs]
  calc _ ≤ _ := hAB _ _ _ hℓ0 hy le_rfl
    _ = _ := by ring

private lemma norm_cuspK_le (hN : 4 ∣ N) (σ : SL(2, ℤ)) (ℓ : ℤ) (c : ℕ) (hN0 : 0 < N) :
    ‖cuspK N n σ ℓ c‖ ≤ c := by
  have hH : (0 : ℝ) < cuspPeriod N := by unfold cuspPeriod; positivity
  unfold cuspK
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    fun r _ => ?_) (by positivity)).trans ?_
  · split_ifs with h
    · rw [norm_mul, norm_psiCusp hN h, one_mul]
      have : (2 * Real.pi * Complex.I * ℓ * r / ((cuspPeriod N : ℂ) * c)) =
          ((2 * Real.pi * ℓ * r / (cuspPeriod N * c) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · simp
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]

open Classical in
private lemma hasSum_fiber (hN : 4 ∣ N) (hN0 : 0 < N) (hn1 : 1 ≤ n)
    {σ : SL(2, ℤ)} (hσ : 0 < σ 1 0 ∨ σ = 1) {s : ℂ} (hs : 2 < s.re) (z : ℍ) {c : ℕ}
    (hc : 0 < c) :
    HasSum (fun ℓ : ℤ => cuspK N n σ ℓ c * ((c : ℂ)) ^ (-(2 * s + n / 2)) * ((z.im : ℂ)) ^ s *
        confl n (ℓ / (cuspPeriod N : ℝ)) z.im s *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ)))
      (∑' d : ℤ, (rowsPos N σ).indicator (fun p => psiCusp n σ p * seed n s z p)
        ((c : ℤ), d)) := by
  set G := (rowsPos N σ).indicator (fun p => psiCusp n σ p * seed n s z p) with hG
  set H : ℝ := (cuspPeriod N : ℝ) with hH_def
  have hH : 0 < H := by rw [hH_def]; unfold cuspPeriod; positivity
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  set K : ℕ := cuspPeriod N * c with hK
  have hK0 : K ≠ 0 := by rw [hK]; unfold cuspPeriod; positivity
  have : NeZero K := ⟨hK0⟩
  have hGs : Summable (fun d : ℤ => G ((c : ℤ), d)) :=
    (summable_rowsTerm hN hn1 σ hs z).prod_factor _
  set C0 : ℂ := ((c : ℂ)) ^ (-(2 * s + n / 2)) * ((z.im : ℂ)) ^ s with hC0
  -- the value of the residue class `r`
  set A : ℕ → ℂ := fun r => if ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ then
    psiCusp n σ ((c : ℤ), (r : ℤ)) * C0 * ∑' m : ℤ, pk n s z.im ((z.re + (r : ℝ) / c) + m * H)
    else 0 with hA
  -- its `ℓ`-expansion
  set T : ℕ → ℤ → ℂ := fun r ℓ => if ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ then
    psiCusp n σ ((c : ℤ), (r : ℤ)) * C0 * ((H : ℂ)⁻¹ * confl n (ℓ / H) z.im s *
      Complex.exp (2 * Real.pi * Complex.I * ℓ * ((z.re + (r : ℝ) / c : ℝ) : ℂ) / H))
    else 0 with hT
  have hterm : ∀ (r : ℕ) (m : ℤ), ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ →
      G ((c : ℤ), m * (K : ℤ) + r) =
        psiCusp n σ ((c : ℤ), (r : ℤ)) * C0 * pk n s z.im ((z.re + (r : ℝ) / c) + m * H) := by
    intro r m hr
    have hd : m * (K : ℤ) + r = (r : ℤ) + m * ((cuspPeriod N : ℤ) * c) := by
      rw [hK]; push_cast; ring
    have harg : z.re + (((r : ℤ) + m * ((cuspPeriod N : ℤ) * (c : ℤ)) : ℤ) : ℝ) / c =
        (z.re + (r : ℝ) / c) + m * H := by
      rw [hH_def]; push_cast; field_simp; ring
    have hseed := seed_eq_of_pos n s z hc ((r : ℤ) + m * ((cuspPeriod N : ℤ) * c))
    rw [harg] at hseed
    rw [hG, hd, Set.indicator_of_mem ((mem_rowsPos_add_iff σ _ _ m).2 hr),
      psiCusp_add_int hN hN0 hσ (by exact_mod_cast hc) hr m, hseed, hC0]
    ring
  have hzero : ∀ (r : ℕ) (m : ℤ), ((c : ℤ), (r : ℤ)) ∉ rowsPos N σ →
      G ((c : ℤ), m * (K : ℤ) + r) = 0 := by
    intro r m hr
    have hd : m * (K : ℤ) + r = (r : ℤ) + m * ((cuspPeriod N : ℤ) * c) := by
      rw [hK]; push_cast; ring
    rw [hG, hd]
    exact Set.indicator_of_notMem (fun h => hr ((mem_rowsPos_add_iff σ _ _ m).1 h)) _
  have hm : ∀ r : ℕ, HasSum (fun m : ℤ => G ((c : ℤ), m * (K : ℤ) + r)) (A r) := by
    intro r
    have hinj : Function.Injective (fun m : ℤ => m * (K : ℤ) + r) := by
      intro a b hab
      have : a * (K : ℤ) = b * K := by simpa using hab
      exact mul_right_cancel₀ (by exact_mod_cast hK0) this
    have hsm : Summable (fun m : ℤ => G ((c : ℤ), m * (K : ℤ) + r)) := hGs.comp_injective hinj
    by_cases hr : ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ
    · have hval : A r = ∑' m : ℤ, G ((c : ℤ), m * (K : ℤ) + r) := by
        rw [tsum_congr (fun m => hterm r m hr), tsum_mul_left, hA]
        simp only [hr, ite_true]
      rw [hval]
      exact hsm.hasSum
    · have hval : A r = 0 := by rw [hA]; simp only [hr, ite_false]
      rw [hval, show (fun m : ℤ => G ((c : ℤ), m * (K : ℤ) + r)) = fun _ => 0 from
        funext fun m => hzero r m hr]
      exact hasSum_zero
  -- the sum over `d` is the sum over the residue classes
  have hsumA : ∑' d : ℤ, G ((c : ℤ), d) = ∑ r ∈ Finset.range K, A r := by
    let e : Fin K × ℤ ≃ ℤ := (Equiv.prodComm (Fin K) ℤ).trans (Int.divModEquiv K).symm
    have h1 : HasSum ((fun d : ℤ => G ((c : ℤ), d)) ∘ e) (∑' d : ℤ, G ((c : ℤ), d)) :=
      (e.hasSum_iff).2 hGs.hasSum
    have h2 : HasSum (fun r : Fin K => A r) (∑' d : ℤ, G ((c : ℤ), d)) :=
      h1.prod_fiberwise (fun r => by
        simpa [e, Int.divModEquiv_symm_apply] using hm r)
    rw [h2.unique (hasSum_fintype _), Fin.sum_univ_eq_sum_range A K]
  have hℓ : ∀ r ∈ Finset.range K, HasSum (T r) (A r) := by
    intro r _
    by_cases hr : ((c : ℤ), (r : ℤ)) ∈ rowsPos N σ
    · rw [hT, hA]
      simp only [hr, ite_true]
      exact (hasSum_poisson hn1 hs hH (z.re + (r : ℝ) / c) z.im_pos).mul_left _
    · rw [hT, hA]
      simp only [hr, ite_false]
      exact hasSum_zero
  rw [hsumA]
  convert hasSum_sum hℓ using 1
  funext ℓ
  simp only [cuspK, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hT]
  dsimp only
  split_ifs with hr
  · have hexp : Complex.exp (2 * Real.pi * Complex.I * ℓ * ((z.re + (r : ℝ) / c : ℝ) : ℂ) / H) =
        Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ℓ * r / ((cuspPeriod N : ℂ) * c)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hH_def]
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have : (cuspPeriod N : ℂ) ≠ 0 := by
        exact_mod_cast (show cuspPeriod N ≠ 0 by unfold cuspPeriod; positivity)
      push_cast
      field_simp
    rw [hexp, hC0]
    simp only [hH_def, Complex.ofReal_natCast]
    ring
  · simp

theorem eisCusp_fourier (hN : 4 ∣ N) (hN0 : 0 < N) (hn3 : 3 ≤ n) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1) {s : ℂ} (hs : 2 < s.re) (z : ℍ) :
    HasSum (fun ℓ : ℤ => cuspZ N n σ ℓ s * ((z.im : ℂ)) ^ s *
        confl n (ℓ / (cuspPeriod N : ℝ)) z.im s *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ)))
      (eisCusp N n σ s z - cuspConst N n σ s z) := by
  have hn1 : 1 ≤ n := by linarith
  set G := (rowsPos N σ).indicator (fun p => psiCusp n σ p * seed n s z p) with hG
  have hGs : Summable G := summable_rowsTerm hN hn1 σ hs z
  have hE : HasSum G (eisCusp N n σ s z) := by
    rw [eisCusp_eq_tsum hN hσ z]
    convert hGs.hasSum using 1
    exact tsum_subtype (rowsPos N σ) (fun p => psiCusp n σ p * seed n s z p)
  set h : ℤ → ℂ := fun c => ∑' d : ℤ, G (c, d) with hh
  have h1 : HasSum h (eisCusp N n σ s z) :=
    hE.prod_fiberwise (fun c => (hGs.prod_factor c).hasSum)
  have h2 : HasSum (fun c : ℕ => h c) (eisCusp N n σ s z) := by
    refine (Function.Injective.hasSum_iff Nat.cast_injective ?_).2 h1
    intro c hc
    have hc' : c < 0 := by
      by_contra h'
      push Not at h'
      exact hc ⟨c.toNat, Int.toNat_of_nonneg h'⟩
    simp only [hh]
    rw [tsum_congr fun d => Set.indicator_of_notMem (not_mem_rowsPos_of_neg hc') _, tsum_zero]
  have h0 : h 0 = cuspConst N n σ s z := by
    simp only [hh]
    rw [tsum_eq_single 1 fun d hd => Set.indicator_of_notMem
      (fun hm => hd (eq_one_of_mem_rowsPos_zero hm)) _]
    unfold cuspConst
    split_ifs with hm
    · rw [Set.indicator_of_mem hm]
      congr 1
      simp [seed, imRow]
    · rw [Set.indicator_of_notMem hm]
  have h3 : HasSum (fun c : ℕ => h ((c + 1 : ℕ) : ℤ))
      (eisCusp N n σ s z - cuspConst N n σ s z) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simp only [Finset.sum_range_one, Nat.cast_zero, h0] at this
    exact this
  -- the double series
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℤ → ℂ, F = fun q => cuspK N n σ q.2 (q.1 + 1) *
      (((q.1 + 1 : ℕ) : ℂ)) ^ (-(2 * s + n / 2)) * ((z.im : ℂ)) ^ s *
      confl n (q.2 / (cuspPeriod N : ℝ)) z.im s *
      Complex.exp (2 * Real.pi * Complex.I * q.2 * z.re / (cuspPeriod N : ℂ)) := ⟨_, rfl⟩
  have hFc : ∀ c : ℕ, HasSum (fun ℓ => F (c, ℓ)) (h ((c + 1 : ℕ) : ℤ)) := fun c => by
    rw [hF]
    exact hasSum_fiber hN hN0 hn1 hσ hs z (c := c + 1) (by omega)
  have hH : (0 : ℝ) < cuspPeriod N := by unfold cuspPeriod; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * s.re + n / 2 := ⟨_, rfl⟩
  have hk2 : 2 < k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hk]; linarith
  have hf1 : Summable (fun c : ℕ => (((c + 1 : ℕ) : ℝ)) ^ (1 - k)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have hcoef : ∀ (c : ℕ) (ℓ : ℤ), ‖cuspK N n σ ℓ (c + 1) *
      (((c + 1 : ℕ) : ℂ)) ^ (-(2 * s + n / 2))‖ ≤ (((c + 1 : ℕ) : ℝ)) ^ (1 - k) := by
    intro c ℓ
    have hre : (-(2 * s + n / 2)).re = -k := by rw [hk]; simp
    have hpos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c), hre, sub_eq_add_neg,
      Real.rpow_add hpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (norm_cuspK_le hN σ ℓ (c + 1) hN0)
      (Real.rpow_nonneg hpos.le _)
  have hf2 : Summable (fun ℓ : ℤ => z.im ^ s.re * ‖confl n (ℓ / (cuspPeriod N : ℝ)) z.im s‖) :=
    (summable_norm_confl hn1 hs hH z.im_pos).mul_left _
  have hFs : Summable F := by
    refine Summable.of_norm_bounded (Summable.mul_of_nonneg hf1 hf2
      (fun c => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun ℓ => mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _))) ?_
    rintro ⟨c, ℓ⟩
    rw [hF]
    dsimp only
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ))‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ) : ℂ) =
        ((2 * Real.pi * ℓ * z.re / cuspPeriod N : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, he, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos, mul_assoc]
    exact mul_le_mul (hcoef c ℓ) le_rfl
      (mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hval : ∑' q, F q = eisCusp N n σ s z - cuspConst N n σ s z :=
    (hFs.hasSum.prod_fiberwise hFc).unique h3
  have hswap : HasSum (F ∘ (Equiv.prodComm ℤ ℕ)) (eisCusp N n σ s z - cuspConst N n σ s z) := by
    rw [← hval]
    exact ((Equiv.prodComm ℤ ℕ).hasSum_iff).2 hFs.hasSum
  refine hswap.prod_fiberwise (fun ℓ => ?_)
  rw [hF]
  have hsumZ : Summable (fun c : ℕ => cuspK N n σ ℓ (c + 1) *
      (((c + 1 : ℕ) : ℂ)) ^ (-(2 * s + n / 2))) :=
    Summable.of_norm_bounded hf1 (fun c => hcoef c ℓ)
  exact ((hsumZ.hasSum.mul_right _).mul_right _).mul_right _


end AnalyticRankExpDecay.Shimura

end

end
