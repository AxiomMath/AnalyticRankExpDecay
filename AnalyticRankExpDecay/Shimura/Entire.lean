module

public import AnalyticRankExpDecay.SymmetricSquare.Imprimitive

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.Convexity
import AnalyticRankExpDecay.Shimura.Glue
import AnalyticRankExpDecay.Shimura.Integral
import AnalyticRankExpDecay.Shimura.RankinSelberg.DirichletSeries
import AnalyticRankExpDecay.Shimura.RankinSelberg.LeftBound
import AnalyticRankExpDecay.Shimura.RankinSelberg.Newform
import AnalyticRankExpDecay.Shimura.ZeroOrder.Reduction
import AnalyticRankExpDecay.Shimura.ZetaFacts
import Mathlib.Tactic.Lemma

/-!
# `F_g` is entire and satisfies the degree-three convexity bound

`F_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}` is entire. Apply
`exists_entire_of_quotients` to `A = Gr` (Shimura's integral, `shimura_reg`),
`B(w) = (w - 1)(w - 1/2) twoFactor q w`, `C = Rr` (Rankin–Selberg, `rankin_reg`) and
`D(w) = zetaReg w ∏_{p ∣ q} (1 - p^{-w})`: `A = B F_g` and `C = D F_g` on `Re w > 1`, so `AD = BC`
everywhere. The zeros of `B` are `1`, `1/2` and, for odd `q`, `w_m = πim/log 2`; `D` does not vanish
at `1`, `1/2` (`ζ(1/2) ≠ 0`) or `w_m` with `m ≠ 0`. At `w = 0` (odd `q`): for `q = 1`,
`D(0) = -ζ(0) ≠ 0`; for `q` a prime power, `C(0) = 0` and `D` has a simple zero; for `q` with at
least two prime factors, `A(0) = 0` by `shimura_reg_zero` and `B` has a simple zero.

The convexity bound follows from `exists_norm_le_of_left_bound`: on right half-planes by the
absolute convergence of the Dirichlet series; on the left line from `F_g = Rr / D`, the bound
`(1 + |t|)^{3 + 4δ}` of `Rr` and `|D(-δ + it)| ≫ |t|^{3/2 + δ}`; finite order from `F_g B = A`.

Finally the two results are transferred to the symmetric square `L`-function of a parameter
system trivial at the primes `p` with `p² ∣ q`, whose Euler product is `F_g`.

## Main results

* `shimura_entire_of_cases`: `F_g` is entire for even level or a level with at most one prime
  factor, where no vanishing at `w = 0` is needed.
* `shimura_entire`: `F_g` is entire.
* `shimura_convexity`: `|F_g(σ + it)| ≪_η (1 + |t|)^{3(1-σ)/2 + η}` on `0 ≤ σ ≤ 1`.
* `exists_isSymmetricSquareContinuationOf`, `exists_norm_symmetricSquareLOf_le`: the same for the
  symmetric square `L`-function of a parameter system.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* S. Gelbart, H. Jacquet, *A relation between automorphic representations of GL(2) and GL(3)*, Ann.
  Sci. École Norm. Sup. (4) 11 (1978), 471–542.
-/

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### The factors `B(w) = (w - 1)(w - 1/2) twoFactor q w` and `D(w) = zetaReg w ∏ (1 - p^{-w})` -/

/-- `B(w) = (w - 1)(w - 1/2) twoFactor q w`. -/
private def bFac (q : ℕ) (w : ℂ) : ℂ := (w - 1) * (w - 1 / 2) * twoFactor q w

/-- `D(w) = (w - 1) ζ(w) ∏_{p ∣ q} (1 - p^{-w})`, regularized at `w = 1`. -/
private def dFac (q : ℕ) (w : ℂ) : ℂ :=
  zetaReg w * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))

private lemma differentiable_twoFactor (q : ℕ) : Differentiable ℂ (twoFactor q) := by
  unfold twoFactor
  split_ifs
  · exact differentiable_const _
  · exact (differentiable_const _).sub
      (by exact_mod_cast differentiable_natCast_cpow_neg (p := 4) (by norm_num))

private lemma differentiable_bFac (q : ℕ) : Differentiable ℂ (bFac q) := by
  unfold bFac
  exact ((differentiable_id.sub_const _).mul (differentiable_id.sub_const _)).mul
    (differentiable_twoFactor q)

private lemma differentiable_dFac (q : ℕ) : Differentiable ℂ (dFac q) := by
  unfold dFac
  refine differentiable_zetaReg.mul ?_
  intro w
  refine DifferentiableAt.fun_finsetProd (fun p hp => ?_)
  exact (differentiableAt_const _).sub
    (differentiable_natCast_cpow_neg (Nat.prime_of_mem_primeFactors hp).ne_zero w)

private lemma one_sub_natCast_cpow_ne_zero {n : ℕ} (hn : 1 < n) {w : ℂ} (hw : 0 < w.re) :
    1 - (n : ℂ) ^ (-w) ≠ 0 := by
  intro h
  have h1 : ‖(n : ℂ) ^ (-w)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_natCast_cpow_neg (by omega)] at h1
  have : (n : ℝ) ^ (-w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by linarith)
  linarith

private lemma prod_one_sub_ne_zero (q : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    one_sub_natCast_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp).one_lt hw

private lemma dFac_eq {q : ℕ} {w : ℂ} (hw : w ≠ 1) : dFac q w = (w - 1) * zetaDel q w := by
  simp [dFac, zetaReg, hw, zetaDel, mul_assoc]

private lemma dFac_ne_zero_of_one_lt {q : ℕ} {w : ℂ} (hw : 1 < w.re) : dFac q w ≠ 0 := by
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  rw [dFac, zetaReg, ite_eq_right hw1]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_one_lt_re hw))
    (prod_one_sub_ne_zero q (by linarith))

private lemma zetaReg_zero : zetaReg 0 = 1 / 2 := by
  simp [zetaReg, riemannZeta_zero]; norm_num

private lemma dFac_one_ne_zero (q : ℕ) : dFac q 1 ≠ 0 := by
  rw [dFac, zetaReg, ite_eq_left rfl, one_mul]
  exact prod_one_sub_ne_zero q (by norm_num)

private lemma dFac_half_ne_zero (q : ℕ) : dFac q (1 / 2) ≠ 0 := by
  have h : (1 / 2 : ℂ) ≠ 1 := by norm_num
  rw [dFac, zetaReg, ite_eq_right h]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) riemannZeta_half_ne_zero)
    (prod_one_sub_ne_zero q (by norm_num))

private lemma bFac_two_ne_zero (q : ℕ) : bFac q 2 ≠ 0 := by
  have ht : twoFactor q 2 ≠ 0 := by
    unfold twoFactor
    split_ifs
    · exact one_ne_zero
    · exact_mod_cast one_sub_natCast_cpow_ne_zero (n := 4) (by norm_num) (w := 2) (by norm_num)
  rw [bFac]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) ht

private lemma twoFactor_eq_zero {q : ℕ} {w : ℂ} (h : twoFactor q w = 0) :
    ¬ 2 ∣ q ∧ (4 : ℂ) ^ (-w) = 1 := by
  unfold twoFactor at h
  split_ifs at h with h2
  · exact absurd h one_ne_zero
  · exact ⟨h2, (sub_eq_zero.mp h).symm⟩

private lemma re_eq_zero_of_four_cpow {w : ℂ} (h : (4 : ℂ) ^ (-w) = 1) : w.re = 0 := by
  have h1 : ‖((4 : ℕ) : ℂ) ^ (-w)‖ = 1 := by exact_mod_cast (by rw [h]; simp)
  rw [norm_natCast_cpow_neg (by norm_num)] at h1
  rcases lt_trichotomy w.re 0 with hr | hr | hr
  · have : (1 : ℝ) < ((4 : ℕ) : ℝ) ^ (-w.re) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  · exact hr
  · have : ((4 : ℕ) : ℝ) ^ (-w.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith

private lemma dFac_ne_zero_of_re_eq_zero {q : ℕ} (hq : ¬ 2 ∣ q) {w : ℂ} (hre : w.re = 0)
    (h0 : w ≠ 0) (h4 : (4 : ℂ) ^ (-w) = 1) : dFac q w ≠ 0 := by
  have hw1 : w ≠ 1 := by rintro rfl; simp at hre
  have him : w.im ≠ 0 := fun h => h0 (Complex.ext (by simp [hre]) (by simp [h]))
  have hw : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [dFac, zetaReg, ite_eq_right hw1]
  refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw1) ?_) ?_
  · rw [hw]; exact riemannZeta_I_mul_ne_zero him
  · refine Finset.prod_ne_zero_iff.mpr fun p hp h => h0 ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hq (Nat.dvd_of_mem_primeFactors hp)
    exact eq_zero_of_four_cpow_eq_one_of_prime_cpow_eq_one hpp hp2 h4 (sub_eq_zero.mp h).symm

private lemma log_natCast_ne_zero {n : ℕ} (hn : 1 < n) : Complex.log (n : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  exact_mod_cast (Real.log_pos (by exact_mod_cast hn)).ne'

private lemma hasDerivAt_natCast_cpow_neg {n : ℕ} (hn : n ≠ 0) (w : ℂ) :
    HasDerivAt (fun w : ℂ => (n : ℂ) ^ (-w)) ((n : ℂ) ^ (-w) * Complex.log n * (-1)) w :=
  (hasDerivAt_neg w).const_cpow (Or.inl (by exact_mod_cast hn))

private lemma deriv_dFac_zero_ne_zero {q p : ℕ} (hpq : q.primeFactors = {p}) :
    deriv (dFac q) 0 ≠ 0 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpq ▸ Finset.mem_singleton_self p)
  have hfun : dFac q = fun w => zetaReg w * (1 - (p : ℂ) ^ (-w)) := by
    funext w; simp [dFac, hpq]
  have h2 : HasDerivAt (fun w => zetaReg w * (1 - (p : ℂ) ^ (-w))) _ 0 :=
    (differentiable_zetaReg 0).hasDerivAt.mul
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_natCast_cpow_neg hp.ne_zero 0))
  rw [hfun, h2.deriv, zetaReg_zero]
  have := log_natCast_ne_zero hp.one_lt
  simpa using this

private lemma deriv_bFac_zero_ne_zero {q : ℕ} (hq : ¬ 2 ∣ q) : deriv (bFac q) 0 ≠ 0 := by
  have hfun : bFac q = fun w => (w - 1) * (w - 1 / 2) * (1 - ((4 : ℕ) : ℂ) ^ (-w)) := by
    funext w; simp [bFac, twoFactor, hq]
  have h2 : HasDerivAt (fun w : ℂ => (w - 1) * (w - 1 / 2) * (1 - ((4 : ℕ) : ℂ) ^ (-w))) _ 0 :=
    (((hasDerivAt_id (0 : ℂ)).sub_const 1).mul ((hasDerivAt_id (0 : ℂ)).sub_const (1 / 2))).mul
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        (hasDerivAt_natCast_cpow_neg (n := 4) (by norm_num) 0))
  rw [hfun, h2.deriv]
  have := log_natCast_ne_zero (n := 4) (by norm_num)
  simpa using this

/-- On `Re w = -δ`, `|D(w)| ≫ (1 + |t|)^{3/2 + δ}` for `|t| ≥ 1`. -/
private lemma norm_dFac_left_lower (q : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ |t| →
      K * (1 + |t|) ^ (3 / 2 + δ) ≤ ‖dFac q (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨c, hc, hζ⟩ := exists_norm_riemannZeta_left_lower hδ hδ'
  have hpδ : ∀ p ∈ q.primeFactors, (1 : ℝ) < (p : ℝ) ^ δ := fun p hp =>
    Real.one_lt_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt) hδ
  have hP : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1) :=
    Finset.prod_pos fun p hp => by linarith [hpδ p hp]
  refine ⟨c * (∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1)) / 2 ^ (3 / 2 + δ), by positivity,
    fun t ht => ?_⟩
  have h3 := hζ t ht
  set w : ℂ := -(δ : ℂ) + (t : ℂ) * Complex.I with hw
  have hwre : w.re = -δ := by simp [w]
  have hwim : w.im = t := by simp [w]
  have hw1 : w ≠ 1 := fun h => by
    have := congrArg Complex.re h
    rw [hwre, Complex.one_re] at this
    linarith
  rw [dFac, zetaReg, ite_eq_right hw1, norm_mul, norm_mul]
  have h1 : |t| ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1)
    simpa [hwim] using this
  have h2 : ∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1) ≤
      ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))‖ := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun p hp => by linarith [hpδ p hp]) (fun p hp => ?_)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := norm_sub_norm_le ((p : ℂ) ^ (-w)) 1
    rw [norm_natCast_cpow_neg hpp.pos, hwre, neg_neg, norm_one, norm_sub_rev] at this
    exact this
  have ht0 : 0 < |t| := by linarith
  have hpow : |t| * |t| ^ (1 / 2 + δ) = |t| ^ (3 / 2 + δ) := by
    rw [show (3 / 2 + δ) = 1 + (1 / 2 + δ) by ring, Real.rpow_add ht0 1 (1 / 2 + δ), Real.rpow_one]
  have hcmp : (1 + |t|) ^ (3 / 2 + δ) / 2 ^ (3 / 2 + δ) ≤ |t| ^ (3 / 2 + δ) := by
    rw [← Real.div_rpow (by positivity) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  calc c * (∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1)) / 2 ^ (3 / 2 + δ) * (1 + |t|) ^ (3 / 2 + δ)
      = c * (∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1)) *
          ((1 + |t|) ^ (3 / 2 + δ) / 2 ^ (3 / 2 + δ)) := by ring
    _ ≤ c * (∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1)) * |t| ^ (3 / 2 + δ) := by gcongr
    _ = |t| * (c * |t| ^ (1 / 2 + δ)) * ∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ - 1) := by
        rw [← hpow]; ring
    _ ≤ ‖w - 1‖ * ‖riemannZeta w‖ * ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))‖ := by
        gcongr

/-! ### `F_g` is entire, and the convexity bound -/

/-- `F_g` is entire, given an entire `A` equal to `(w - 1)(w - 1/2) G_g(w)` on `Re w > 1` that
vanishes at `0` when the level is odd with at least two prime factors. -/
private lemma entire_core (hRP : RamanujanPetersson) (g : HolomorphicNewform) {A : ℂ → ℂ}
    (hA : Differentiable ℂ A)
    (hAe : ∀ w : ℂ, 1 < w.re → A w = (w - 1) * (w - 1 / 2) * symSqImp2 g w)
    (hA0 : ¬ 2 ∣ level g → 2 ≤ (level g).primeFactors.card → A 0 = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = symSqImp g s := by
  obtain ⟨Rr, hRd, hRe, hR0⟩ := rankin_reg g
  have hAD : ∀ w, A w * dFac (level g) w = bFac (level g) w * Rr w := by
    refine congrFun (eq_of_eq_on_re_gt (σ := 1) (f := fun w => A w * dFac (level g) w)
      (g := fun w => bFac (level g) w * Rr w) (hA.mul (differentiable_dFac _))
      ((differentiable_bFac _).mul hRd) fun w hw => ?_)
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    rw [hAe w hw, hRe w hw, dFac_eq hw1, rankinSelf_eq hRP g hw, symSqImp2_eq, bFac]
    ring
  have hloc : ∀ w₀, bFac (level g) w₀ ≠ 0 ∨ dFac (level g) w₀ ≠ 0 ∨
      (A w₀ = 0 ∧ deriv (bFac (level g)) w₀ ≠ 0) ∨
      (Rr w₀ = 0 ∧ deriv (dFac (level g)) w₀ ≠ 0) := by
    intro w₀
    by_cases hB : bFac (level g) w₀ ≠ 0
    · exact Or.inl hB
    rw [not_not] at hB
    rcases mul_eq_zero.mp hB with h12 | h2
    · rcases mul_eq_zero.mp h12 with h1 | h1
      · exact Or.inr (Or.inl (by rw [sub_eq_zero.mp h1]; exact dFac_one_ne_zero _))
      · exact Or.inr (Or.inl (by rw [sub_eq_zero.mp h1]; exact dFac_half_ne_zero _))
    · obtain ⟨hodd, h4⟩ := twoFactor_eq_zero h2
      have hre : w₀.re = 0 := re_eq_zero_of_four_cpow h4
      by_cases h0 : w₀ = 0
      · subst h0
        rcases Nat.lt_or_ge ((level g).primeFactors.card) 2 with hc | hc
        · rcases (by omega : (level g).primeFactors.card = 0 ∨ (level g).primeFactors.card = 1)
            with hc0 | hc1
          · refine Or.inr (Or.inl ?_)
            rw [dFac, Finset.card_eq_zero.mp hc0, Finset.prod_empty, mul_one, zetaReg_zero]
            norm_num
          · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
            have hq1 : 1 < level g := by
              by_contra hle
              have : (level g).primeFactors = ∅ := by
                interval_cases h : level g <;> simp
              rw [this] at hp
              exact Finset.empty_ne_singleton p hp
            exact Or.inr (Or.inr (Or.inr ⟨hR0 hq1, deriv_dFac_zero_ne_zero hp⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hA0 hodd hc, deriv_bFac_zero_ne_zero hodd⟩))
      · exact Or.inr (Or.inl (dFac_ne_zero_of_re_eq_zero hodd hre h0 h4))
  obtain ⟨F, hFd, -, hFD⟩ := exists_entire_of_quotients hA (differentiable_bFac (level g)) hRd
    (differentiable_dFac (level g)) ⟨2, bFac_two_ne_zero _⟩
    ⟨2, dFac_ne_zero_of_one_lt (by norm_num)⟩ hAD hloc
  refine ⟨F, hFd, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  apply mul_right_cancel₀ (dFac_ne_zero_of_one_lt (q := level g) hs)
  rw [hFD s, hRe s hs, rankinSelf_eq hRP g hs, dFac_eq hs1]
  ring

/-- `F_g` is entire, for even level or a level with at most one prime factor. -/
theorem shimura_entire_of_cases (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (hg : 2 ∣ level g ∨ (level g).primeFactors.card ≤ 1) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re →
      F s = riemannZeta (2 * s) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) *
        LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) s := by
  obtain ⟨Gr, hGd, hGe, -⟩ := shimura_reg hRP g
  exact entire_core hRP g hGd hGe fun hodd hc => by
    rcases hg with h | h
    · exact absurd h hodd
    · omega

/-- **`F_g` is entire** (Shimura 1975, with the Rankin–Selberg comparison at the points where the
factor `1 - 4^{-w}` vanishes). -/
theorem shimura_entire (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re →
      F s = riemannZeta (2 * s) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) *
        LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) s := by
  by_cases hres : ¬ 2 ∣ level g ∧ 2 ≤ (level g).primeFactors.card
  · obtain ⟨Gr, hGd, hGe, hG0⟩ :=
      shimura_reg_zero hRP g (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hres.1))
    exact entire_core hRP g hGd hGe fun _ _ => hG0
  · refine shimura_entire_of_cases hRP g ?_
    by_cases h2 : 2 ∣ level g
    · exact Or.inl h2
    · exact Or.inr (by omega)

/-- **The degree-three convexity bound for `F_g`** on `0 ≤ Re s ≤ 1` (exponent
`3(1-σ)/2 + η`), for any entire `F` continuing `F_g`. -/
theorem shimura_convexity (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFe : ∀ s : ℂ, 1 < s.re →
      F s = riemannZeta (2 * s) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) *
        LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η) := by
  obtain ⟨Rr, hRd, hRe, -⟩ := rankin_reg g
  obtain ⟨Gr, hGd, hGe, hGb⟩ := shimura_reg hRP g
  have hFe' : ∀ s : ℂ, 1 < s.re → F s = symSqImp g s := hFe
  have hFD : ∀ w, F w * dFac (level g) w = Rr w := by
    refine congrFun (eq_of_eq_on_re_gt (σ := 1) (f := fun w => F w * dFac (level g) w) (g := Rr)
      (hF.mul (differentiable_dFac _)) hRd fun w hw => ?_)
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    rw [hFe' w hw, hRe w hw, dFac_eq hw1, rankinSelf_eq hRP g hw]
    ring
  have hFB : ∀ w, (w - 1) * (w - 1 / 2) * twoFactor (level g) w * F w = Gr w := by
    refine congrFun (eq_of_eq_on_re_gt (σ := 1)
      (f := fun w => (w - 1) * (w - 1 / 2) * twoFactor (level g) w * F w) (g := Gr)
      ((differentiable_bFac _).mul hF) hGd fun w hw => ?_)
    rw [hFe' w hw, hGe w hw, symSqImp2_eq]
    ring
  have hRight : ∀ σ₀ : ℝ, 1 < σ₀ → ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖F s‖ ≤ D := by
    intro σ₀ hσ₀
    obtain ⟨D, hD0, hD⟩ := symSqImp_bounded hRP g σ₀ hσ₀
    exact ⟨D, hD0, fun s hs => by rw [hFe' s (by linarith)]; exact hD s hs⟩
  have hGr : ∃ A B : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ B * Real.exp (‖s‖ ^ A) := by
    obtain ⟨A, B, hb⟩ := hGb 3
    obtain ⟨A', B', hb'⟩ := finiteOrder_of_mul_twoFactor hF (level g) (T := 2) (A := A) (B := B)
      (fun w hw => by rw [hFB w]; exact hb w (by linarith))
    exact ⟨A', B', fun s h1 h2 => hb' s (abs_le.mpr ⟨by linarith, h2⟩)⟩
  have hLeft : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, ∀ t : ℝ,
      ‖F (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 / 2 + 3 * δ) := by
    intro δ hδ hδ'
    obtain ⟨C₁, hC₁⟩ := exists_norm_rankinSelf_left_le g hRd hRe δ hδ hδ'
    obtain ⟨K, hK, hD⟩ := norm_dFac_left_lower (level g) hδ hδ'
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t : ℝ => F (-(δ : ℂ) + (t : ℂ) * Complex.I))
      (hF.continuous.comp (by fun_prop)).continuousOn
    refine ⟨max (C₁ / K) M, fun t => ?_⟩
    have hX : 1 ≤ (1 + |t|) ^ (3 / 2 + 3 * δ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
    rcases le_or_gt 1 |t| with ht | ht
    · have hDt := hD t ht
      have hRt := hC₁ t
      rw [← hFD, norm_mul] at hRt
      set w : ℂ := -(δ : ℂ) + (t : ℂ) * Complex.I
      have hY : 0 < (1 + |t|) ^ (3 / 2 + δ) := by positivity
      have hsplit : (1 + |t|) ^ (3 + 4 * δ) =
          (1 + |t|) ^ (3 / 2 + 3 * δ) * (1 + |t|) ^ (3 / 2 + δ) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      have h1 : ‖F w‖ * K * (1 + |t|) ^ (3 / 2 + δ) ≤
          C₁ * (1 + |t|) ^ (3 / 2 + 3 * δ) * (1 + |t|) ^ (3 / 2 + δ) := by
        calc ‖F w‖ * K * (1 + |t|) ^ (3 / 2 + δ)
            = ‖F w‖ * (K * (1 + |t|) ^ (3 / 2 + δ)) := by ring
          _ ≤ ‖F w‖ * ‖dFac (level g) w‖ := by gcongr
          _ ≤ C₁ * (1 + |t|) ^ (3 + 4 * δ) := hRt
          _ = _ := by rw [hsplit]; ring
      have h2 : ‖F w‖ * K ≤ C₁ * (1 + |t|) ^ (3 / 2 + 3 * δ) := le_of_mul_le_mul_right h1 hY
      have h3 : ‖F w‖ ≤ C₁ / K * (1 + |t|) ^ (3 / 2 + 3 * δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hK]; exact h2
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hMt := hM t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hMt
      calc ‖F (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := hMt
        _ ≤ max (C₁ / K) M := le_max_right _ _
        _ ≤ max (C₁ / K) M * (1 + |t|) ^ (3 / 2 + 3 * δ) :=
          le_mul_of_one_le_right (hM0.trans (le_max_right _ _)) hX
  exact exists_norm_le_of_left_bound hF hRight hLeft hGr

/-! ### The symmetric square of a parameter system -/

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

theorem exists_isSymmetricSquareContinuationOf (hRP : RamanujanPetersson)
    (hΦ : IsFormParameterSystem Φ) (h1 : SymSquareTrivialAtSq Φ) (g : HolomorphicNewform) :
    ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f := by
  obtain ⟨F, hFd, hFe⟩ := shimura_entire hRP g
  refine ⟨F, hFd, fun s hs => ?_⟩
  rw [symmetricSquareEulerProductOf_eq_imprimitive hRP hΦ h1 g hs, hFe s hs]

theorem exists_norm_symmetricSquareLOf_le (hRP : RamanujanPetersson)
    (hΦ : IsFormParameterSystem Φ) (h1 : SymSquareTrivialAtSq Φ) :
    ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
        ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η) := by
  intro g
  have hex := exists_isSymmetricSquareContinuationOf hRP hΦ h1 g
  have hspec : IsSymmetricSquareContinuationOf Φ g (symmetricSquareLOf Φ g) := by
    simp only [symmetricSquareLOf, dite_eq_left hex]
    exact hex.choose_spec
  refine shimura_convexity hRP g hspec.1 (fun s hs => ?_)
  rw [hspec.2 s hs, symmetricSquareEulerProductOf_eq_imprimitive hRP hΦ h1 g hs]

end AnalyticRankExpDecay.Shimura

end

end
