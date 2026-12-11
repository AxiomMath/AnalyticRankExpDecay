module

public import Mathlib.NumberTheory.DirichletCharacter.Basic

public import AnalyticRankExpDecay.Twists.Defs

import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Lemma

/-!
# The Pólya–Vinogradov inequality

There is an absolute constant `C` such that `‖∑_{A < n ≤ B} χ(n)‖ ≤ C √m log(2m)` for every
nonprincipal primitive Dirichlet character `χ` modulo `m` and all real `A < B`. The proof expands
`χ` as a finite Fourier series normalized by its Gauss sum, bounds each additive-character sum
over an interval geometrically by `2 / ‖1 - e(a)‖`, and sums `‖1 - e(a)‖⁻¹ ≪ m / min(r, m - r)`
over the nonzero residues `a = r` with the harmonic bound.

The file also contains two definitions used across the development: entire functions of order at
most one, and the factorization of the reciprocal local polynomial at a prime.

## Main definitions

* `EntireOrderAtMostOne`: `‖F z‖ ≤ K exp(K ‖z‖^{1+ε})` for every `ε > 0`.

## Main results

* `polya_vinogradov`: the Pólya–Vinogradov inequality.
* `reciprocalLocalPolynomial_eval_eq`: `Q_{g,p}(X) = (1 - α_g(p) X)(1 - β_g(p) X)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74, Springer,
  New York, 2000, Ch. 23.
-/

@[expose] public section

open scoped BigOperators

open Set Filter

namespace AnalyticRankExpDecay

/-- Pólya–Fourier expansion of a primitive Dirichlet character: `χ` is a Gauss-sum-normalized
finite Fourier series, `χ n = (τ(χ)/m)·∑_{a mod m} e(an/m)·χ⁻¹(-a)`. -/
private lemma polya_fourier {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (n : ZMod N) :
    χ n = (gaussSum χ ZMod.stdAddChar / (N : ℂ)) *
      ∑ a : ZMod N, (ZMod.stdAddChar (a * n) : ℂ) * χ⁻¹ (-a) := by
  let Φ : ZMod N → ℂ := fun j => χ j
  have hdft' : ZMod.dft (ZMod.dft Φ) (-n) = (N : ℂ) * χ n := by
    have h := congrFun (ZMod.dft_dft (Φ := Φ)) (-n)
    simpa [Φ] using h
  have hFT (j : ZMod N) : ZMod.dft Φ j = χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar := by
    simpa [Φ] using
      DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum (χ := χ) hχ j
  have hdft2 : ZMod.dft (ZMod.dft Φ) (-n) =
      ∑ j : ZMod N, (ZMod.stdAddChar (-(j * (-n))) : ℂ) * ZMod.dft Φ j := by
    have h2 := congrFun (ZMod.dft_def (Φ := ZMod.dft Φ)) (-n)
    convert h2 using 1
  have hneg : ∀ j : ZMod N, -(j * (-n)) = j * n := by
    intro j
    ring
  calc
    χ n = (N : ℂ)⁻¹ * (ZMod.dft (ZMod.dft Φ) (-n)) := by
      rw [hdft']
      field_simp [NeZero.ne N]
    _ = (N : ℂ)⁻¹ * (∑ j : ZMod N,
          (ZMod.stdAddChar (j * n) : ℂ) * (χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar)) := by
      congr 1
      rw [hdft2]
      congr 1
      funext j
      rw [hneg j, hFT j]
    _ = (N : ℂ)⁻¹ * ((∑ j : ZMod N, (ZMod.stdAddChar (j * n) : ℂ) * χ⁻¹ (-j)) *
          gaussSum χ ZMod.stdAddChar) := by
      congr 1
      rw [Finset.sum_mul]
      congr 1
      funext x
      ring
    _ = (gaussSum χ ZMod.stdAddChar) * (N : ℂ)⁻¹ *
        (∑ a : ZMod N, (ZMod.stdAddChar (a * n) : ℂ) * χ⁻¹ (-a)) := by
      ring
    _ = (gaussSum χ ZMod.stdAddChar / (N : ℂ)) *
      ∑ a : ZMod N, (ZMod.stdAddChar (a * n) : ℂ) * χ⁻¹ (-a) := by
      rw [div_eq_mul_inv]

/-- The value of the standard additive character of `ZMod N` has norm one. -/
private lemma stdAddChar_norm_eq_one {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  rcases ZMod.intCast_surjective a with ⟨j, hj⟩
  rw [← hj, ZMod.stdAddChar_coe]
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)).re = 0 := by
    have hI : 2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ) =
        Complex.I * ((2 * Real.pi * (j : ℂ)) / (N : ℂ)) := by
      ring
    rw [hI, Complex.mul_re]
    have hbim : ((2 * Real.pi * (j : ℂ)) / (N : ℂ)).im = 0 := by
      rw [Complex.div_im]
      simp
    simp [hbim]
  rw [hre]
  simp

/-- The standard additive character is injective, so it is `1` only at `0`. -/
private lemma stdAddChar_ne_one {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    (ZMod.stdAddChar a : ℂ) ≠ 1 := by
  intro h
  have h' : ZMod.stdAddChar a = ZMod.stdAddChar (0 : ZMod N) := by
    simpa [AddChar.map_zero_eq_one] using h
  exact ha (ZMod.injective_stdAddChar (N := N) h')

/-- `|∑_{k < L} z^k| ≤ 2 |1 - z|⁻¹` for unit complex `z ≠ 1`. -/
private lemma geom_range_bound (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, z ^ k‖ ≤ 2 * ‖1 - z‖⁻¹ := by
  by_cases hL : L = 0
  · subst L
    simp
  · have hge := geom_sum_mul z L
    have hmul := congrArg (fun x : ℂ => ‖x‖) hge
    rw [norm_mul, norm_sub_rev] at hmul
    have hzL_sub : ‖z ^ L - 1‖ ≤ 2 := by
      have h1 : ‖z ^ L‖ = 1 := by rw [norm_pow, hz]; simp
      have hone : ‖(1 : ℂ)‖ = 1 := by norm_num
      have hle := norm_sub_le (z ^ L) 1
      nlinarith [h1, hone]
    have hnz1 : ‖1 - z‖ ≠ 0 := by
      intro h
      apply hz1
      have hz10 : ‖z - 1‖ = 0 := by
        rw [norm_sub_rev z 1]
        exact h
      exact sub_eq_zero.mp (norm_eq_zero.mp hz10)
    calc
      ‖∑ k ∈ Finset.range L, z ^ k‖ ≤ ‖∑ k ∈ Finset.range L, z ^ k‖ * (‖1 - z‖ * ‖1 - z‖⁻¹) := by
        have h2 : ‖1 - z‖ * ‖1 - z‖⁻¹ = (1 : ℝ) := by field_simp [hnz1]
        rw [h2]
        simp
      _ ≤ ‖∑ k ∈ Finset.range L, z ^ k‖ * ‖1 - z‖ * ‖1 - z‖⁻¹ := by
        rw [mul_assoc]
      _ = ‖z ^ L - 1‖ * ‖1 - z‖⁻¹ := by
        rw [hmul]
      _ ≤ 2 * ‖1 - z‖⁻¹ := by
        exact mul_le_mul_of_nonneg_right hzL_sub (inv_nonneg.mpr (norm_nonneg _))

/-- Geometric bound for an additive-character sum over an integer interval:
`|∑_{M < n ≤ N} e(an)| ≤ 2/|1 - e(a)|` for `a ≠ 0`. -/
private lemma addChar_geom_sum_bound_zmod {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0)
    (M N : ℤ) :
    ‖∑ n ∈ Finset.Ioc M N, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ ≤
      2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹ := by
  by_cases hMN : M < N
  · let L : ℕ := (N - M : ℤ).toNat
    have hL : (L : ℤ) = N - M := Int.toNat_of_nonneg (by omega)
    have hrefinex : (∑ n ∈ Finset.Ioc M N, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)) =
        ∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * (((M + 1 + (k : ℤ) : ℤ)) : ZMod m)) : ℂ) := by
      refine Finset.sum_bij (M := ℂ) (s := Finset.Ioc M N) (t := Finset.range L)
        (fun (n : ℤ) _ => (n - (M + 1)).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_range]
        have hn_lo : M + 1 ≤ n := by
          have : M < n := (Finset.mem_Ioc.mp hn).1
          omega
        have hn_hi : n ≤ N := (Finset.mem_Ioc.mp hn).2
        have hpos : 0 ≤ n - (M + 1) := by omega
        have hlt : (n - (M + 1) : ℤ) < (L : ℤ) := by
          rw [hL]
          omega
        exact (Int.toNat_lt hpos).mpr hlt
      · intro n₁ hn₁ n₂ hn₂ h
        have h₁ : (n₁ - (M + 1)).toNat = n₁ - (M + 1) := Int.toNat_of_nonneg (by
          have : M < n₁ := (Finset.mem_Ioc.mp hn₁).1
          omega)
        have h₂ : (n₂ - (M + 1)).toNat = n₂ - (M + 1) := Int.toNat_of_nonneg (by
          have : M < n₂ := (Finset.mem_Ioc.mp hn₂).1
          omega)
        have : n₁ - (M + 1) = n₂ - (M + 1) := by
          rw [← h₁, ← h₂]
          exact congrArg Int.ofNat h
        have : n₁ = n₂ := by
          omega
        exact this
      · intro k hk
        let n : ℤ := M + 1 + (k : ℤ)
        refine ⟨n, ?_, ?_⟩
        · simp [Finset.mem_Ioc, n]
          have hklt : (k : ℤ) < (L : ℤ) := by exact_mod_cast (Finset.mem_range.mp hk)
          rw [hL] at hklt
          constructor
          · omega
          · omega
        · dsimp [n]
          have hsum : (M + 1 + (k : ℤ)) - (M + 1) = (k : ℤ) := by ring
          rw [hsum]
          rfl
      · intro n hn
        have hn_lo : M + 1 ≤ n := by
          have h' : M < n := (Finset.mem_Ioc.mp hn).1
          omega
        have hpos : 0 ≤ n - (M + 1) := by omega
        have hk : (n - (M + 1)).toNat = n - (M + 1) := Int.toNat_of_nonneg hpos
        apply congrArg (fun x : ZMod m => (ZMod.stdAddChar (a * x) : ℂ))
        have hn' : (n : ZMod m) = ((↑((M + 1 + (n - (M + 1)).toNat : ℤ))) : ZMod m) := by
          apply congrArg (fun z : ℤ => (z : ZMod m))
          rw [hk]
          omega
        simpa using hn'
    rw [hrefinex]
    have hper (k : ℕ) (hk : k ∈ Finset.range L) :
        (ZMod.stdAddChar (a * (((M + 1 + (k : ℤ) : ℤ)) : ZMod m)) : ℂ) =
          (ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod m)) : ℂ) *
            (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ) := by
      have hzsum : (a * (((M + 1 + (k : ℤ) : ℤ)) : ZMod m)) =
          a * ((M + 1 : ℤ) : ZMod m) + a * ((k : ℤ) : ZMod m) := by
        have hcast : (((M + 1 + (k : ℤ) : ℤ)) : ZMod m) =
            ((M + 1 : ℤ) : ZMod m) + ((k : ℤ) : ZMod m) := by
          simp
        rw [hcast, mul_add]
      rw [hzsum]
      exact AddChar.map_add_eq_mul (ZMod.stdAddChar) (a * ((M + 1 : ℤ) : ZMod m))
        (a * ((k : ℤ) : ZMod m))
    have hfactor :
        (∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * (((M + 1 + (k : ℤ) : ℤ)) : ZMod m)) : ℂ)) =
        (ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod m)) : ℂ) *
          (∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ)) := by
      calc
        (∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * (((M + 1 + (k : ℤ) : ℤ)) : ZMod m)) : ℂ))
            = ∑ k ∈ Finset.range L, ((ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod m)) : ℂ) *
                (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ)) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hper k hk
        _ = (ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod m)) : ℂ) *
              (∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ)) := by
              rw [← Finset.mul_sum]
    rw [hfactor, norm_mul]
    have hnM : ‖(ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod m)) : ℂ)‖ = 1 := by
      exact stdAddChar_norm_eq_one _
    rw [hnM, one_mul]
    have hsum : ‖∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ)‖ ≤
        2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹ := by
      let z : ℂ := ZMod.stdAddChar a
      have hz1 : z ≠ 1 := by
        dsimp [z]
        exact stdAddChar_ne_one ha
      have hzn : ‖z‖ = 1 := by
        dsimp [z]
        exact stdAddChar_norm_eq_one a
      have hpow (k : ℕ) : (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ) = z ^ k := by
        dsimp [z]
        have hk : ((k : ℤ) : ZMod m) = ((k : ℕ) : ZMod m) := by norm_num
        have hzsmul : (a * ((k : ℤ) : ZMod m) : ZMod m) = k • a := by
          rw [hk]
          symm
          rw [mul_comm]
          exact nsmul_eq_mul k a
        rw [hzsmul]
        exact AddChar.map_nsmul_eq_pow (ZMod.stdAddChar) k a
      calc
        ‖∑ k ∈ Finset.range L, (ZMod.stdAddChar (a * ((k : ℤ) : ZMod m)) : ℂ)‖
            = ‖∑ k ∈ Finset.range L, z ^ k‖ := by
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              exact hpow k
        _ ≤ 2 * ‖1 - z‖⁻¹ := geom_range_bound z hzn hz1 L
        _ = 2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹ := by
              simp [z]
    exact hsum
  · have hIoc : Finset.Ioc M N = ∅ := by
      ext n
      simp [Finset.mem_Ioc]
      omega
    rw [hIoc]
    simp

/-- Explicit value of the standard additive character: `e(a) = exp (2πi·a/m)`. -/
private lemma stdAddChar_val_eq {m : ℕ} [NeZero m] (a : ZMod m) :
    (ZMod.stdAddChar a : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := m) (a.val : ℤ)
  simpa [ZMod.natCast_zmod_val] using h

/-- `‖1 - e^{2πi r/m}‖ = 2|sin(π r/m)|`. -/
private lemma norm_one_sub_exp_stdAddChar {m : ℕ} (r : ℕ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))‖ =
      |2 * Real.sin (Real.pi * (r : ℝ) / (m : ℝ))| := by
  let x : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
  have hx_even : x / 2 = Real.pi * (r : ℝ) / (m : ℝ) := by dsimp [x]; ring
  have harg : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) := by
    congr 1
    dsimp [x]
    rw [Complex.ofReal_div]
    push_cast
    ring
  have h := Complex.norm_exp_I_mul_ofReal_sub_one x
  rw [← harg]
  rw [show ‖1 - Complex.exp (Complex.I * (x : ℂ))‖ =
      ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ by rw [norm_sub_rev]]
  rw [h, hx_even]
  simp [Real.norm_eq_abs]

/-- For `a ∈ ZMod m`, `‖1 - e(a)‖ ≥ 4·r·(m-r)/m²` with `r = a.val`. -/
private lemma norm_one_sub_stdAddChar_ge {m : ℕ} [NeZero m] (a : ZMod m) :
    4 * (a.val : ℝ) * (m - a.val : ℝ) / (m : ℝ) ^ 2 ≤
      ‖1 - (ZMod.stdAddChar a : ℂ)‖ := by
  let r : ℕ := a.val
  let w : ℕ := min r (m - r)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hrlt : r < m := by
    dsimp [r]
    exact ZMod.val_lt a
  have hval : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) := by
    rw [stdAddChar_val_eq a]
  have hw2nat : 2 * w ≤ m := by
    dsimp [w]
    have ha1 : min r (m - r) ≤ r := Nat.min_le_left r (m - r)
    have ha2 : min r (m - r) ≤ m - r := Nat.min_le_right r (m - r)
    omega
  have hw : (w : ℝ) ≤ (m : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmR : (2 : ℝ) * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw2nat
    nlinarith [hmR]
  have hsin_eq : Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) =
      Real.sin (Real.pi * (w : ℝ) / (m : ℝ)) := by
    dsimp [w]
    by_cases h : r ≤ m - r
    · rw [min_eq_left h]
    · have h' : m - r ≤ r := by omega
      rw [min_eq_right h']
      have harg' : Real.pi * ((m - r : ℕ) : ℝ) / (m : ℝ) =
          Real.pi - Real.pi * (r : ℝ) / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : (r : ℕ) ≤ m)]
        field_simp [hm0.ne']
      rw [harg', Real.sin_pi_sub]
  have hsin_lb : 4 * (w : ℝ) / (m : ℝ) ≤ 2 * Real.sin (Real.pi * (w : ℝ) / (m : ℝ)) := by
    have hwm' : (w : ℝ) / (m : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      norm_num
      have hmR : (2 : ℝ) * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw2nat
      nlinarith [hmR]
    have hwm : Real.pi * (w : ℝ) / (m : ℝ) ≤ Real.pi / 2 := by
      calc
        Real.pi * (w : ℝ) / (m : ℝ) = Real.pi * ((w : ℝ) / (m : ℝ)) := by ring
        _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hwm' Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (w : ℝ) / (m : ℝ)) hwm
    calc
      4 * (w : ℝ) / (m : ℝ) = 2 * (2 / Real.pi * (Real.pi * (w : ℝ) / (m : ℝ))) := by
        field_simp [hm0.ne', Real.pi_ne_zero]
        ring
      _ ≤ 2 * Real.sin (Real.pi * (w : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hmin_nat : r * (m - r) ≤ m * w := by
    dsimp [w]
    by_cases h : r ≤ m - r
    · rw [min_eq_left h]
      simpa [mul_comm] using (Nat.mul_le_mul_left r (Nat.sub_le m r))
    · have h' : m - r ≤ r := by omega
      rw [min_eq_right h']
      exact Nat.mul_le_mul_right (m - r) (by omega)
  have h_le4 : 4 * (r : ℝ) * (m - r : ℝ) / (m : ℝ) ^ 2 ≤ 4 * (w : ℝ) / (m : ℝ) := by
    have hle3 : (r : ℝ) * (m - r : ℝ) / (m : ℝ) ≤ (w : ℝ) := by
      rw [div_le_iff₀ hm0]
      have hc : ((r * (m - r) : ℕ) : ℝ) ≤ ((m * w : ℕ) : ℝ) := by exact_mod_cast hmin_nat
      rw [Nat.cast_mul] at hc
      rw [Nat.cast_mul] at hc
      rw [Nat.cast_sub (le_of_lt hrlt)] at hc
      simpa [mul_comm, mul_left_comm, mul_assoc] using hc
    calc
      4 * (r : ℝ) * (m - r : ℝ) / (m : ℝ) ^ 2 =
          (4 / (m : ℝ)) * ((r : ℝ) * (m - r : ℝ) / (m : ℝ)) := by
        field_simp [hm0.ne']
      _ ≤ (4 / (m : ℝ)) * (w : ℝ) := mul_le_mul_of_nonneg_left hle3 (by positivity)
      _ = 4 * (w : ℝ) / (m : ℝ) := by ring
  calc
    4 * (a.val : ℝ) * (m - a.val : ℝ) / (m : ℝ) ^ 2 ≤ 4 * (w : ℝ) / (m : ℝ) := by
      simpa [r] using h_le4
    _ ≤ 2 * Real.sin (Real.pi * (w : ℝ) / (m : ℝ)) := hsin_lb
    _ = 2 * Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) := by rw [hsin_eq]
    _ = |2 * Real.sin (Real.pi * (r : ℝ) / (m : ℝ))| := by
      have hrdiv : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast (le_of_lt hrlt))
      have hsinr : 0 ≤ Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) := by
        refine Real.sin_nonneg_of_mem_Icc ?_
        constructor
        · positivity
        · calc Real.pi * (r : ℝ) / (m : ℝ) = Real.pi * ((r : ℝ) / (m : ℝ)) := by ring
            _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hrdiv Real.pi_pos.le
            _ = Real.pi := by ring
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hsinr)]
    _ = ‖1 - (ZMod.stdAddChar a : ℂ)‖ := by
      rw [hval]
      rw [norm_one_sub_exp_stdAddChar r]

/-- The bijection between nonzero elements of `ZMod m` and `Fin (m - 1)`, sending `a` to
`a.val - 1` and its inverse to `i.1 + 1`. -/
private def residueSubtypeEquiv {m : ℕ} [NeZero m] :
    {a : ZMod m // a ≠ 0} ≃ Fin (m - 1) where
  toFun a := ⟨a.1.val - 1, by
    have hv : a.1.val < m := ZMod.val_lt a.1
    have hz : a.1.val ≠ 0 := (ZMod.val_ne_zero a.1).mpr a.2
    omega⟩
  invFun i := ⟨(i.1 + 1 : ZMod m), by
    have hlt : i.1 + 1 < m := by
      have hi : i.1 < m - 1 := i.2
      omega
    intro h
    have hval : (((i.1 + 1 : ℕ) : ZMod m).val) = i.1 + 1 := by
      rw [ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt hlt]
    have hcontra : ((↑(i.1 + 1 : ℕ) : ZMod m).val) = 0 := by
      simpa using (congrArg (fun z : ZMod m => z.val) h)
    have habs : i.1 + 1 = 0 := hval.symm.trans hcontra
    omega⟩
  left_inv a := by
    have ha1 : 1 ≤ a.1.val := by exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero a.1).mpr a.2)
    apply Subtype.ext
    change (↑(a.1.val - 1) + 1 : ZMod m) = a.1
    calc
      (↑(a.1.val - 1) + 1 : ZMod m) = (↑((a.1.val - 1) + 1 : ℕ) : ZMod m) := by norm_num
      _ = (↑(a.1.val) : ZMod m) := by rw [Nat.sub_add_cancel ha1]
      _ = a.1 := ZMod.natCast_zmod_val a.1
  right_inv i := by
    have hlt : i.1 + 1 < m := by
      have hi : i.1 < m - 1 := i.2
      omega
    ext
    dsimp
    have hsum : (↑(i.1 : ZMod m) + 1 : ZMod m) = (↑(i.1 + 1 : ℕ) : ZMod m) := by norm_num
    rw [hsum]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega

/-- `∑_{i : Fin n} 1/(i+1) = harmonic n` (as real numbers). -/
private lemma fin_sum_inv_succ {n : ℕ} :
    (∑ i : Fin n, (((i.1 + 1 : ℕ) : ℝ)⁻¹)) = (harmonic n : ℝ) := by
  rw [Finset.sum_fin_eq_sum_range]
  rw [show (harmonic n : ℝ) = ∑ x ∈ Finset.range n, (((x + 1 : ℕ) : ℝ)⁻¹) by simp [harmonic]]
  refine Finset.sum_congr rfl ?_
  intro x hx
  simp [(Finset.mem_range.mp hx)]

/-- `∑_{a ≠ 0} 1/a.val = harmonic (m - 1)` (as real numbers). -/
private lemma sum_inv_val_eq_harmonic {m : ℕ} [NeZero m] :
    (∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℕ) : ℝ)⁻¹) = (harmonic (m - 1) : ℝ) := by
  calc
    (∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℕ) : ℝ)⁻¹)
        = ∑ a : {a : ZMod m // a ≠ 0},
            (((((residueSubtypeEquiv (m := m) a).1 + 1 : ℕ) : ℝ)⁻¹)) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hval : a.1.val = (residueSubtypeEquiv (m := m) a).1 + 1 := by
            have ha1 : 1 ≤ a.1.val := by exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero a.1).mpr a.2)
            dsimp [residueSubtypeEquiv]
            omega
          simp [hval]
    _ = ∑ i : Fin (m - 1), (((i.1 + 1 : ℕ) : ℝ)⁻¹) := by
          exact (Equiv.sum_comp (residueSubtypeEquiv (m := m))
            (fun i : Fin (m - 1) => (((i.1 + 1 : ℕ) : ℝ)⁻¹)))
    _ = (harmonic (m - 1) : ℝ) := fin_sum_inv_succ

/-- `(-a).val = m - a.val` for a nonzero residue modulo `m`. -/
private lemma val_neg_eq {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    (-a).val = m - a.val := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hz : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr ha
  have hlt : a.val < m := ZMod.val_lt a
  let x : ℕ := (-a).val
  have hx0 : x < m := by
    dsimp [x]
    exact ZMod.val_lt (-a)
  have hsum : (x + a.val) % m = 0 := by
    have h : (-a + a).val = (0 : ZMod m).val := by
      simp
    rw [ZMod.val_add] at h
    simpa [x] using h
  have hdiv : m ∣ (x + a.val) := (Nat.dvd_iff_mod_eq_zero).2 hsum
  obtain ⟨k, hk⟩ := hdiv
  have hlt2 : x + a.val < 2 * m := by
    nlinarith [hx0, hlt]
  have hpos : 0 < x + a.val := by omega
  have hkge1 : 1 ≤ k := by
    have hkpos : 0 < k := by
      have : (x + a.val) ≠ 0 := by omega
      have hk0ne : k ≠ 0 := by
        intro h0
        have : x + a.val = 0 := by simpa [h0] using hk
        omega
      omega
    omega
  have hkl : k ≤ 1 := by
    have ht : m * k < m * 2 := by
      nlinarith [hk, hlt2, hmpos]
    have hklt : k < 2 := (Nat.mul_lt_mul_left hmpos).mp ht
    omega
  have hk1 : k = 1 := by omega
  have : x + a.val = m := by simpa [hk1] using hk
  dsimp [x] at this
  omega

/-- The negation map on nonzero elements of `ZMod m` is a bijection. -/
private def negResidueEquiv {m : ℕ} [NeZero m] : {a : ZMod m // a ≠ 0} ≃ {a : ZMod m // a ≠ 0} where
  toFun a := ⟨-a.1, by
    intro hh
    exact a.2 (by simpa using congrArg Neg.neg hh)⟩
  invFun a := ⟨-a.1, by
    intro hh
    exact a.2 (by simpa using congrArg Neg.neg hh)⟩
  left_inv a := by
    ext
    simp
  right_inv a := by
    ext
    simp

/-- `∑_{a ≠ 0} 1/(m - a.val) = harmonic (m - 1)`. -/
private lemma sum_inv_compl_eq_harmonic {m : ℕ} [NeZero m] :
    (∑ a : {a : ZMod m // a ≠ 0}, ((m - a.1.val : ℕ) : ℝ)⁻¹) = (harmonic (m - 1) : ℝ) := by
  calc
    (∑ a : {a : ZMod m // a ≠ 0}, ((m - a.1.val : ℕ) : ℝ)⁻¹)
        = ∑ a : {a : ZMod m // a ≠ 0}, ((((-a.1 : ZMod m).val : ℕ) : ℝ)⁻¹) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hneg : (-a.1).val = m - a.1.val := val_neg_eq a.2
          simp [hneg]
    _ = (∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℕ) : ℝ)⁻¹) := by
          have hsum :
              (∑ a : {a : ZMod m // a ≠ 0}, (((negResidueEquiv (m := m) a).1.val : ℕ) : ℝ)⁻¹) =
              ∑ b : {b : ZMod m // b ≠ 0}, (((b.1.val : ℕ) : ℝ)⁻¹) := by
            exact Equiv.sum_comp (negResidueEquiv (m := m))
              (fun b : {b : ZMod m // b ≠ 0} => (((b.1.val : ℕ) : ℝ)⁻¹))
          rw [← hsum]
          apply Finset.sum_congr rfl
          intro a ha
          have h' : (-a.1 : ZMod m) = (negResidueEquiv (m := m) a).1 := by
            rfl
          simp [h']
    _ = (harmonic (m - 1) : ℝ) := sum_inv_val_eq_harmonic

/-- For `m ≥ 2`, `∑_{a ≠ 0} ‖1 - e(a)‖⁻¹` is `O(m log m)` through the harmonic-sum estimate. -/
private lemma sum_inv_one_sub_stdAddChar_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) ≤
      (m : ℝ) * (1 + Real.log (m : ℝ)) := by
  let f : ZMod m → ℝ := fun a => ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hsplit : (∑ a : ZMod m, if a = 0 then (0 : ℝ) else f a) =
      ∑ a : {a : ZMod m // a ≠ 0}, f a.1 := by
    trans (∑ a : ZMod m, if a ≠ 0 then f a else (0 : ℝ))
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = 0
      · simp [h]
      · simp [h]
    · rw [← Finset.sum_filter (s := Finset.univ) (p := fun a : ZMod m => a ≠ 0) f]
      have hs : ∀ x : ZMod m,
          x ∈ (Finset.univ : Finset (ZMod m)).filter (fun a => a ≠ 0) ↔ x ≠ 0 := by
        intro x
        simp
      rw [Finset.sum_subtype ((Finset.univ : Finset (ZMod m)).filter (fun a => a ≠ 0)) hs f]
  -- per-term bound (real-sub form matching `norm_one_sub_stdAddChar_ge`)
  have hb : ∀ a : {a : ZMod m // a ≠ 0}, f a.1 ≤
      (m : ℝ) ^ 2 / (4 * (a.1.val : ℝ) * ((m : ℝ) - (a.1.val : ℝ))) := by
    intro a
    have hge := norm_one_sub_stdAddChar_ge a.1
    have hv0 : 0 < (a.1.val : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a.1).mpr a.2))
    have hdn : 0 < (((m - a.1.val : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.sub_pos_of_lt (ZMod.val_lt a.1))
    have hd : 0 < (m : ℝ) - (a.1.val : ℝ) := by
      rwa [Nat.cast_sub (le_of_lt (ZMod.val_lt a.1))] at hdn
    have hB : 0 < 4 * (a.1.val : ℝ) * ((m : ℝ) - (a.1.val : ℝ)) / (m : ℝ) ^ 2 := by positivity
    have hnorm : 0 < ‖1 - (ZMod.stdAddChar a.1 : ℂ)‖ := lt_of_lt_of_le hB hge
    have hinv : f a.1 ≤ (4 * (a.1.val : ℝ) * ((m : ℝ) - (a.1.val : ℝ)) / (m : ℝ) ^ 2)⁻¹ := by
      dsimp [f]
      exact (inv_le_inv₀ hnorm hB).mpr hge
    exact hinv.trans_eq (by field_simp [hm0.ne', hv0.ne', hd.ne'])
  have hsumm : (∑ a : {a : ZMod m // a ≠ 0}, f a.1) ≤
      (m : ℝ) / 4 * ((∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℝ)⁻¹)) +
        (∑ a : {a : ZMod m // a ≠ 0}, (((m - a.1.val : ℕ) : ℝ)⁻¹))) := by
    calc
      (∑ a : {a : ZMod m // a ≠ 0}, f a.1)
          ≤ ∑ a : {a : ZMod m // a ≠ 0},
              ((m : ℝ) ^ 2 / (4 * (a.1.val : ℝ) * ((m : ℝ) - (a.1.val : ℝ)))) := by
            exact Finset.sum_le_sum (fun a _ => hb a)
      _ = ∑ a : {a : ZMod m // a ≠ 0},
            ((m : ℝ) / 4 * (((a.1.val : ℝ)⁻¹) + (((m - a.1.val : ℕ) : ℝ)⁻¹))) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Nat.cast_sub (le_of_lt (ZMod.val_lt a.1))]
            have hv0 : (a.1.val : ℝ) ≠ 0 := by
              exact ne_of_gt
                (by exact_mod_cast (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a.1).mpr a.2)))
            have hd : (m : ℝ) - (a.1.val : ℝ) ≠ 0 := by
              have : 0 < (((m - a.1.val : ℕ) : ℝ)) := by
                exact_mod_cast (Nat.sub_pos_of_lt (ZMod.val_lt a.1))
              exact ne_of_gt (by rwa [Nat.cast_sub (le_of_lt (ZMod.val_lt a.1))] at this)
            field_simp [hm0.ne', hv0, hd]
            ring
      _ = (m : ℝ) / 4 * ((∑ a : {a : ZMod m // a ≠ 0}, ((((a.1.val : ℕ) : ℝ)⁻¹))) +
            (∑ a : {a : ZMod m // a ≠ 0}, ((((m - a.1.val : ℕ) : ℝ)⁻¹)))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            simp [mul_add]
  have hharm : (∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℝ)⁻¹)) +
        (∑ a : {a : ZMod m // a ≠ 0}, (((m - a.1.val : ℕ) : ℝ)⁻¹)) ≤
        2 * (harmonic (m - 1) : ℝ) := by
    rw [sum_inv_val_eq_harmonic, sum_inv_compl_eq_harmonic]
    exact (le_of_eq (by ring))
  have hharm_le : (harmonic (m - 1) : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    have h1 : (harmonic (m - 1) : ℝ) ≤ 1 + Real.log (m - 1 : ℕ) :=
      harmonic_le_one_add_log (m - 1)
    have h2 : Real.log (m - 1 : ℕ) ≤ Real.log (m : ℝ) := by
      have : (m - 1 : ℕ) ≤ (m : ℕ) := by omega
      exact Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < m)))
        (by exact_mod_cast this)
    nlinarith
  have hfin : (m : ℝ) / 2 * (harmonic (m - 1) : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) := by
    have hposm : 0 ≤ (m : ℝ) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hharm_le hposm
    have hlogpos : (0 : ℝ) < 1 + Real.log (m : ℝ) := by
      have : (0 : ℝ) ≤ Real.log (m : ℝ) := by
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      linarith
    nlinarith
  calc
    (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹)
        = ∑ a : {a : ZMod m // a ≠ 0}, f a.1 := hsplit
    _ ≤ (m : ℝ) / 4 * ((∑ a : {a : ZMod m // a ≠ 0}, ((a.1.val : ℝ)⁻¹)) +
            (∑ a : {a : ZMod m // a ≠ 0}, (((m - a.1.val : ℕ) : ℝ)⁻¹))) := hsumm
    _ ≤ (m : ℝ) / 4 * (2 * (harmonic (m - 1) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (m : ℝ) / 2 * (harmonic (m - 1) : ℝ) := by ring
    _ ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) := hfin

/-- Pólya–Vinogradov: there is an absolute constant `C` such that for every nonprincipal
primitive Dirichlet character `χ` of conductor `m` (i.e. a primitive character modulo `m`)
and all real `A < B`, `|∑_{A < n ≤ B} χ(n)| ≤ C √m log (2m)`. -/
theorem polya_vinogradov :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ ≠ 1 → ∀ A B : ℝ, A < B →
        ‖∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, χ (n : ZMod m)‖ ≤ C * Real.sqrt m * Real.log (2 * m) := by
  refine ⟨3, by norm_num, ?_⟩
  intro m hm0 χ hχprim hχne1 A B hAB
  by_cases hm1 : m = 1
  · -- m = 1: the only Dirichlet character is trivial, contradicting χ ≠ 1
    exfalso
    apply hχne1
    ext a
    subst m
    have hχ : χ (a : ZMod 1) = 1 := by
      have ha : (a : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
      rw [ha]
      exact MulChar.map_one χ
    have hone : (1 : DirichletCharacter ℂ 1) (a : ZMod 1) = 1 := by
      exact MulChar.one_apply (⟨a, rfl⟩ : IsUnit (a : ZMod 1))
    rw [hχ, hone]
  · have hm2 : 2 ≤ m := by
      have h1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))
      have h1lt : 1 < m := Nat.lt_of_le_of_ne h1 (by exact fun hs => hm1 hs.symm)
      exact Nat.succ_le_of_lt h1lt
    let S : Finset ℤ := Finset.Ioc ⌊A⌋ ⌊B⌋
    let G : ℂ := gaussSum χ ZMod.stdAddChar
    have hGN : ‖G‖ = Real.sqrt (m : ℝ) := by
      simpa [G] using (DirichletCharacter.norm_gaussSum_stdAddChar (χ := χ) (N := m) hχprim)
    have hχinv0 : χ⁻¹ (0 : ZMod m) = 0 := by
      have hnunit : ¬ IsUnit (0 : ZMod m) := by
        rw [isUnit_zero_iff]
        intro hz
        have hm1' : m = 1 := (ZMod.one_eq_zero_iff (n := m)).mp hz.symm
        exact hm1 hm1'
      exact MulChar.map_nonunit (χ⁻¹ : MulChar (ZMod m) ℂ) hnunit
    -- Fourier expansion of the character sum
    have hmain : (∑ n ∈ S, χ (n : ZMod m)) = (G / (m : ℂ)) *
        ∑ a : ZMod m, χ⁻¹ (-a) * (∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)) := by
      calc
        (∑ n ∈ S, χ (n : ZMod m))
            = ∑ n ∈ S, (G / (m : ℂ)) *
                (∑ a : ZMod m, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ) * χ⁻¹ (-a)) := by
              apply Finset.sum_congr rfl
              intro n _
              exact polya_fourier (χ := χ) (N := m) hχprim n
        _ = (G / (m : ℂ)) * ∑ n ∈ S,
              (∑ a : ZMod m, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ) * χ⁻¹ (-a)) := by
              rw [Finset.mul_sum]
        _ = (G / (m : ℂ)) * (∑ a : ZMod m,
              (∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ) * χ⁻¹ (-a))) := by
              rw [Finset.sum_comm]
        _ = (G / (m : ℂ)) * ∑ a : ZMod m,
              χ⁻¹ (-a) * (∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)) := by
              congr 1
              apply Finset.sum_congr rfl
              intro a _
              rw [← Finset.sum_mul]
              ring
    -- triangle inequality: |∑ χ| ≤ |G|/m · ∑_a |χ⁻¹(-a)|·|∑_n e(a n)|
    have hN1 : ‖∑ n ∈ S, χ (n : ZMod m)‖ ≤ (Real.sqrt (m : ℝ) / (m : ℝ)) *
        ∑ a : ZMod m, ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ := by
      rw [hmain, norm_mul]
      have hGdiv : ‖G / (m : ℂ)‖ = Real.sqrt (m : ℝ) / (m : ℝ) := by
        rw [norm_div, hGN]
        congr 1
        norm_num
      rw [hGdiv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        ‖∑ a : ZMod m, χ⁻¹ (-a) * (∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ))‖
            ≤ ∑ a : ZMod m, ‖χ⁻¹ (-a) * (∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ))‖ := by
              exact norm_sum_le _ _
        _ = ∑ a : ZMod m, ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ := by
              apply Finset.sum_congr rfl
              intro a _
              rw [norm_mul]
    -- bound each term: a=0 term vanishes; a≠0 via the geometric bound
    have hterm : ∀ a : ZMod m,
        ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ ≤
          if a = 0 then (0 : ℝ) else 2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹ := by
      intro a
      by_cases ha : a = 0
      · subst a
        simp [hχinv0]
      · have hgeom := addChar_geom_sum_bound_zmod (m := m) (a := a) ha ⌊A⌋ ⌊B⌋
        have hnormle : ‖χ⁻¹ (-a)‖ ≤ 1 := by
          exact DirichletCharacter.norm_le_one (χ⁻¹) (-a)
        have hmsqrt : 0 ≤ ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ := by positivity
        have hmul := mul_le_mul hnormle hgeom hmsqrt (by positivity)
        simpa [ha, S] using hmul
    have hsum_bound : (∑ a : ZMod m,
        ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖) ≤
        2 * (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) := by
      calc
        (∑ a : ZMod m, ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖)
            ≤ ∑ a : ZMod m, (if a = 0 then (0 : ℝ) else 2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) := by
              exact Finset.sum_le_sum (fun a _ => hterm a)
        _ = 2 * (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) := by
              have hsplit (a : ZMod m) :
                  (if a = 0 then (0 : ℝ) else 2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) =
                  2 * (if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) := by
                by_cases ha' : a = 0 <;> simp [ha']
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              exact hsplit a
    have hinv : (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹) ≤
        (m : ℝ) * (1 + Real.log (m : ℝ)) := sum_inv_one_sub_stdAddChar_le hm2
    have hN2 : ‖∑ n ∈ S, χ (n : ZMod m)‖ ≤
        (Real.sqrt (m : ℝ) / (m : ℝ)) * (2 * ((m : ℝ) * (1 + Real.log (m : ℝ)))) := by
      calc
        ‖∑ n ∈ S, χ (n : ZMod m)‖ ≤
            (Real.sqrt (m : ℝ) / (m : ℝ)) * ∑ a : ZMod m,
              ‖χ⁻¹ (-a)‖ * ‖∑ n ∈ S, (ZMod.stdAddChar (a * (n : ZMod m)) : ℂ)‖ := hN1
        _ ≤ (Real.sqrt (m : ℝ) / (m : ℝ)) *
              (2 * (∑ a : ZMod m, if a = 0 then (0 : ℝ) else ‖1 - (ZMod.stdAddChar a : ℂ)‖⁻¹)) := by
              exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ ≤ (Real.sqrt (m : ℝ) / (m : ℝ)) * (2 * ((m : ℝ) * (1 + Real.log (m : ℝ)))) := by
              gcongr
    -- final: 2√m(1+log m) ≤ 3√m log(2m)
    have hN3 : (Real.sqrt (m : ℝ) / (m : ℝ)) * (2 * ((m : ℝ) * (1 + Real.log (m : ℝ)))) ≤
        3 * Real.sqrt (m : ℝ) * Real.log (2 * (m : ℕ) : ℝ) := by
      have hm' : (m : ℝ) > 0 := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
      have hsq : Real.sqrt (m : ℝ) / (m : ℝ) * (2 * ((m : ℝ) * (1 + Real.log (m : ℝ)))) =
          2 * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) := by
        field_simp [hm'.ne']
      rw [hsq]
      have hlogm : 0 ≤ Real.log (m : ℝ) := by
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlog2ml : Real.log (2 * (m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
        rw [show (2 * (m : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) by norm_num]
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm'.ne']
      have hsuf : 2 * (1 + Real.log (m : ℝ)) ≤ 3 * Real.log (2 * (m : ℕ) : ℝ) := by
        rw [hlog2ml]
        nlinarith [Real.log_two_gt_d9, hlogm]
      have hs30 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hgoal : 2 * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ≤
          3 * Real.sqrt (m : ℝ) * Real.log (2 * (m : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsuf hs30
        nlinarith [hmul]
      exact hgoal
    exact le_trans hN2 hN3

/-- An entire function `F : ℂ → ℂ` has order at most one if for every `ε > 0` there is `K` with
`‖F z‖ ≤ K exp (K ‖z‖^(1+ε))` for all `z`. -/
def EntireOrderAtMostOne (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z : ℂ,
    ‖F z‖ ≤ K * Real.exp (K * ‖z‖ ^ (1 + ε))

/-- For every prime `p` and `X ∈ ℂ`, `Q_{g,p}(X) = (1 - α_g(p) X)(1 - β_g(p) X)`. -/
theorem reciprocalLocalPolynomial_eval_eq (g : HolomorphicNewform) (p : ℕ) (X : ℂ) :
    (reciprocalLocalPolynomial g p).eval X =
      (1 - satakeAlpha g p * X) * (1 - satakeBeta g p * X) := by
  let L : ℂ := (normalizedHeckeCoeff g p : ℝ)
  let e : ℂ := if p ∣ level g then 0 else 1
  have hlhs : (reciprocalLocalPolynomial g p).eval X = 1 - L * X + e * X ^ 2 := by
    by_cases hpdiv : p ∣ level g
    · simp [reciprocalLocalPolynomial, L, e, hpdiv]
    · simp [reciprocalLocalPolynomial, L, e, hpdiv]
  have hα : satakeAlpha g p = (L + Complex.sqrt (L ^ 2 - 4 * e)) / 2 := by
    dsimp [satakeAlpha, L, e]
    congr 2
    rw [Complex.sqrt]
    norm_num
  have hβ : satakeBeta g p = (L - Complex.sqrt (L ^ 2 - 4 * e)) / 2 := by
    dsimp [satakeBeta, L, e]
    congr 2
    ring_nf
    rw [Complex.sqrt]
    norm_num
  let S : ℂ := Complex.sqrt (L ^ 2 - 4 * e)
  have hS : S ^ 2 = L ^ 2 - 4 * e := by
    dsimp [S]
    rw [Complex.sqrt]
    exact Complex.cpow_nat_inv_pow (L ^ 2 - 4 * e) (n := 2) (by norm_num)
  rw [hlhs, hα, hβ]
  calc
    1 - L * X + e * X ^ 2 = 1 - L * X + (L ^ 2 - S ^ 2) / 4 * X ^ 2 := by
      rw [hS]
      ring
    _ = (1 - (L + S) / 2 * X) * (1 - (L - S) / 2 * X) := by
      ring


section

open MeasureTheory Filter Topology

/-- The value of `Q_{f,p}` as a quadratic. -/
lemma reciprocalLocalPolynomial_eval_eq_quadratic (f : HolomorphicNewform) (p : ℕ)
    (w : ℂ) : (reciprocalLocalPolynomial f p).eval w =
      1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * w + (if p ∣ level f then 0 else 1) * w ^ 2 := by
  by_cases hpdiv : p ∣ level f
  · simp [reciprocalLocalPolynomial, hpdiv]
  · simp [reciprocalLocalPolynomial, hpdiv]

end

end AnalyticRankExpDecay

end
