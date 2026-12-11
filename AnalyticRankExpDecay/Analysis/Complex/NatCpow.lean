module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Lemma

/-!
# Complex powers of natural numbers

Norms, exponential forms and differentiability of `n ^ s` for natural `n` and complex `s`, and of
`x ^ w` for positive real `x`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Complex

/-- For a prime `p` and `Re s > 0`, `‖p ^ (-s)‖ < 1`. -/
theorem norm_natCast_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- The norm of a positive real base complex power. -/
lemma norm_ofReal_cpow_eq_rpow_re {Y : ℝ} (hY : 0 < Y) (w : ℂ) : ‖(Y : ℂ) ^ w‖ = Y ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hY w

/-- `((p^k : ℕ) : ℂ)^s = ((p : ℂ)^s)^k`. -/
theorem natCast_pow_cpow (p k : ℕ) (s : ℂ) : (((p ^ k : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- `‖p ^ (-z)‖ = p ^ (-Re z)` for `p > 0`. -/
lemma norm_natCast_cpow_neg {p : ℕ} (hp : 0 < p) (z : ℂ) :
    ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hp]
  simp

/-- `w ↦ p ^ (-w)` is entire for `p ≠ 0`. -/
theorem differentiable_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ (fun w : ℂ => (p : ℂ) ^ (-w)) :=
  differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hp))

/-- `n ^ (-1/2)` is the real number `n ^ (-1/2)`. -/
lemma natCast_cpow_neg_half (n : ℕ) :
    (n : ℂ) ^ (-(1 / 2 : ℂ)) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  ring_nf

/-- For `1 < p` and `Re z > 0`, `‖p ^ (-z)‖ < 1`. -/
theorem norm_natCast_cpow_neg_lt_one_of_one_lt {p : ℕ} (hp : 1 < p) {z : ℂ} (hz : 0 < z.re) :
    ‖(p : ℂ) ^ (-z)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp)
  simp [hz]

/-- `p^s = e^{s log p}`. -/
theorem natCast_cpow_eq_exp {p : ℕ} (hp : 0 < p) (s : ℂ) :
    (p : ℂ) ^ s = Complex.exp ((Real.log p : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 2
  rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- `((a/b : ℝ) : ℂ)^{-z} = b^z a^{-z}` for `a, b > 0`. -/
lemma ofReal_div_cpow_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (((a / b : ℝ)) : ℂ) ^ (-z) = (b : ℂ) ^ z * (a : ℂ) ^ (-z) := by
  have hbinv : ((b⁻¹ : ℝ) : ℂ) ^ (-z) = (b : ℂ) ^ z := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_ne_zero.symm), Complex.cpow_neg,
      inv_inv]
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le
    (inv_nonneg.mpr hb.le), hbinv, mul_comm]

/-- `((n/R : ℝ) : ℂ)^{-w} = n^{-w} R^{w}` for `R > 0`. -/
theorem natCast_div_cpow_neg {n : ℕ} {R : ℝ} (hR : 0 < R) (w : ℂ) :
    (((n : ℝ) / R : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-w) * (R : ℂ) ^ w := by
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n)
    (inv_nonneg.mpr hR.le), Complex.ofReal_natCast, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hR.le]; exact Real.pi_ne_zero.symm)]
  rw [Complex.cpow_neg (R : ℂ) w, inv_inv]

end AnalyticRankExpDecay
