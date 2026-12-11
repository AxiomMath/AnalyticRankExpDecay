module

public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.Shimura.Confluent.Basic
import AnalyticRankExpDecay.Shimura.CuspDirichlet.Main
import AnalyticRankExpDecay.Shimura.Eisenstein.Basic
import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Props
import AnalyticRankExpDecay.Shimura.Glue
import AnalyticRankExpDecay.Shimura.Theta

/-!
# The normalized Eisenstein series is entire in `s`, with moderate growth at every cusp

`E**(z, s) = (w - 1)(w - 1/2) ζ(2w) ∏_{p ∣ N} (1 - p^{-2w}) E(z, s)` (`eisNorm`,
`w = 2s + k - 1`) extends from `Re s > 2` to an entire function of `s` for every `z`, continuous in
`z`, with `|E**(στ, s)| Im(στ)^{n/4} ≤ B e^{|s|^A} (Im τ)^A` for all `σ ∈ SL₂(ℤ)` and `τ ∈ 𝒟`, on
every vertical strip.

The continuation is the Fourier series `cuspSeries` at the cusp `∞`
(`Eisenstein/Continuation/Series.lean`, `Eisenstein/Continuation/Props.lean`): its constant term
involves `(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2)`, which is entire, and its non-constant terms
`(w - 1/2) Zf ℓ s · Cf (ℓ/H) y s · y^s e(ℓx/H)` are entire and summable locally uniformly, since
`e^{-π|ℓ|y/H}` beats `(1 + |ℓ|)^A`. It satisfies `‖E(z, s)‖ ≤ G(s) (y + 1/y)^P` on all of `ℍ`. The
cusp bound follows from the `Γ₀(N)`-invariance of `‖E(z, s)‖ Im(z)^{n/4}`, continued from
`Re s > 2` by the identity theorem, and the bound `Im(gτ) + Im(gτ)⁻¹ ≤ C_g Im τ` on `𝒟` for each
of the finitely many coset representatives `g` of `Γ₀(N) \ SL₂(ℤ)`.

## Main results

* `AnalyticRankExpDecay.Shimura.eis_continuation`: the entire continuation and its bound at the cusps.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 3.
* D. Goldfeld, J. Hundley, *Automorphic Representations and L-Functions for the General Linear
  Group*, Vol. I, Cambridge Studies in Advanced Mathematics 129, Cambridge University Press,
  Cambridge, 2011.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open Eisenstein

private theorem eisCusp_one' (N : ℕ) (n : ℤ) (s : ℂ) (z : ℍ) :
    eisCusp N n 1 s z = shimuraEis N n s z := by
  simp [eisCusp]

private theorem im_smul_eq' (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / Complex.normSq (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) :=
  ModularGroup.im_smul_eq_div_normSq g z

private theorem denom_ne_zero' (g : SL(2, ℤ)) (z : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) ≠ 0 :=
  UpperHalfPlane.denom_ne_zero g z

private theorem norm_rpow_mul_div_normSq_rpow {X : ℂ} (hX : X ≠ 0) (b : ℝ) {y : ℝ} (hy : 0 < y)
    (k : ℕ) :
    (‖X‖ ^ (1 / 2 : ℝ)) ^ (2 * (k : ℤ) - 1) * b *
        (y / Complex.normSq X) ^ ((2 * (k : ℝ) - 1) / 4) =
      b * y ^ ((2 * (k : ℝ) - 1) / 4) := by
  have hXp : 0 < ‖X‖ := norm_pos_iff.2 hX
  rw [← Real.rpow_intCast, ← Real.rpow_mul hXp.le, Real.div_rpow hy.le (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
  have e : (1 / 2 : ℝ) * ((2 * (k : ℤ) - 1 : ℤ) : ℝ) = ((2 : ℕ) : ℝ) * ((2 * (k : ℝ) - 1) / 4) := by
    push_cast; ring
  rw [e]
  have : 0 < ‖X‖ ^ (((2 : ℕ) : ℝ) * ((2 * (k : ℝ) - 1) / 4)) := Real.rpow_pos_of_pos hXp _
  field_simp

/-- For `g ∈ SL₂(ℤ)` there is `C ≥ 1` with `Im(gτ) + Im(gτ)⁻¹ ≤ C Im τ` and `Im(gτ) ≤ C Im τ`
on the fundamental domain. -/
private theorem exists_im_smul_bound (g : SL(2, ℤ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ ModularGroup.fd,
      (g • τ).im + (g • τ).im⁻¹ ≤ C * τ.im ∧ (g • τ).im ≤ C * τ.im := by
  set c : ℝ := ((g 1 0 : ℤ) : ℝ)
  set d : ℝ := ((g 1 1 : ℤ) : ℝ)
  set K : ℝ := 5 * (|c| + |d|) ^ 2 + 1 with hK
  have hK0' : 0 ≤ K := by positivity
  refine ⟨4 / 3 + K + 1, by linarith, fun τ hτ => ?_⟩
  have hy : 0 < τ.im := τ.im_pos
  have h34 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hx : |τ.re| ≤ 1 / 2 := hτ.2
  set D : ℝ := Complex.normSq (((g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((g 1 1 : ℤ) : ℂ)) with hD
  have hDe : D = (c * τ.re + d) ^ 2 + (c * τ.im) ^ 2 := by
    rw [hD, Complex.normSq_apply]
    simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [show c = ((g 1 0 : ℤ) : ℝ) from rfl, show d = ((g 1 1 : ℤ) : ℝ) from rfl]
    ring
  have hD0 : 0 < D := by
    rw [hD]; exact Complex.normSq_pos.2 (denom_ne_zero' g τ)
  have hDlow : 3 / 4 ≤ D := by
    rw [hDe]
    by_cases hc0 : (g 1 0 : ℤ) = 0
    · have hd0 : (g 1 1 : ℤ) ≠ 0 := by
        intro hd
        apply denom_ne_zero' g τ
        rw [hc0, hd]; simp
      have hd1 : (1 : ℝ) ≤ d ^ 2 := by
        have : (1 : ℤ) ≤ (g 1 1) ^ 2 := by
          have := Int.one_le_abs hd0; nlinarith [sq_abs (g 1 1)]
        change (1 : ℝ) ≤ ((g 1 1 : ℤ) : ℝ) ^ 2
        exact_mod_cast this
      have hc0' : c = 0 := by simp [c, hc0]
      rw [hc0']; nlinarith
    · have hc1 : (1 : ℝ) ≤ c ^ 2 := by
        have : (1 : ℤ) ≤ (g 1 0) ^ 2 := by
          have := Int.one_le_abs hc0; nlinarith [sq_abs (g 1 0)]
        change (1 : ℝ) ≤ ((g 1 0 : ℤ) : ℝ) ^ 2
        exact_mod_cast this
      nlinarith [sq_nonneg (c * τ.re + d)]
  have hDup : D ≤ K * τ.im ^ 2 := by
    rw [hDe, hK]
    have h1 : |c * τ.re + d| ≤ |c| + |d| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg c]
    have h2 : (c * τ.re + d) ^ 2 ≤ (|c| + |d|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (c * τ.im) ^ 2 ≤ (|c| + |d|) ^ 2 * τ.im ^ 2 := by
      rw [mul_pow, ← sq_abs c]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_nonneg d]) 2) (sq_nonneg _)
    have : 0 ≤ (|c| + |d|) ^ 2 := sq_nonneg _
    nlinarith
  have him : (g • τ).im = τ.im / D := im_smul_eq' g τ
  have hup : (g • τ).im ≤ 4 / 3 * τ.im := by
    rw [him, div_le_iff₀ hD0]; nlinarith
  have hinv : (g • τ).im⁻¹ ≤ K * τ.im := by
    rw [him, inv_div, div_le_iff₀ hy]; nlinarith
  have hK0 : 0 ≤ K := by positivity
  constructor <;> nlinarith

theorem eis_continuation {N : ℕ} (hN : 4 ∣ N) (hN0 : 0 < N) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) :
    ∃ E : ℂ → ℍ → ℂ,
      (∀ z : ℍ, Differentiable ℂ (fun s => E s z)) ∧
      (∀ s : ℂ, Continuous (E s)) ∧
      (∀ (s : ℂ) (z : ℍ), 2 < s.re → E s z = eisNorm N k s * shimuraEis N (2 * k - 1) s z) ∧
      (∀ T : ℝ, ∃ A B : ℝ, ∀ s : ℂ, |s.re| ≤ T → ∀ σ : SL(2, ℤ), ∀ τ ∈ ModularGroup.fd,
        ‖E s (σ • τ)‖ * (σ • τ).im ^ ((2 * (k : ℝ) - 1) / 4) ≤
          B * Real.exp (‖s‖ ^ A) * τ.im ^ A) := by
  classical
  have : NeZero N := ⟨hN0.ne'⟩
  have hn1 : (1 : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
  have hodd : Odd (2 * (k : ℤ) - 1) := ⟨(k : ℤ) - 1, by ring⟩
  obtain ⟨Cf, hCd, hCe, hCc, hCb⟩ := confl_continuation hn1
  obtain ⟨Zf, hZd, hZne, hZ0, hZb⟩ := cuspZ_continuation hN hN0 hk hke
  -- the continuation: the Fourier expansion at `∞`, continued term by term
  let E : ℂ → ℍ → ℂ := cuspSeries Zf Cf N k 1
  have hEd : ∀ z, Differentiable ℂ (fun s => E s z) := fun z =>
    differentiable_cuspSeries hN0 hZd hZb hCd hCb 1 z
  have hEeq : ∀ s z, 2 < s.re → E s z = eisNorm N k s * shimuraEis N (2 * k - 1) s z := by
    intro s z hs
    rw [show E s z = cuspSeries Zf Cf N k 1 s z from rfl,
      cuspSeries_eq hN hN0 hk (Or.inr rfl) hZne hZ0 hCe hs z]
    exact congrArg _ (eisCusp_one' N _ s z)
  refine ⟨E, hEd, fun s => continuous_cuspSeries hN0 hZd hZb hCd hCc hCb 1 s, hEeq, ?_⟩
  -- the transformation law under `Γ₀(N)`, continued in `s`
  have hE_gamma : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ (s : ℂ) (z : ℍ),
      E s (γ • z) = (starRingEnd ℂ (shimuraJ γ z)) ^ (2 * (k : ℤ) - 1) * E s z := by
    intro γ hγ s z
    have := eq_of_eq_on_re_gt (f := fun s => E s (γ • z))
      (g := fun s => (starRingEnd ℂ (shimuraJ γ z)) ^ (2 * (k : ℤ) - 1) * E s z)
      (hEd _) ((hEd z).const_mul _) (fun s hs => by
        rw [hEeq s _ hs, hEeq s z hs, shimuraEis_smul hN hγ]
        ring)
    exact congrFun this s
  -- coset representatives `σ = γ g_r`
  have hdecomp : ∀ σ : SL(2, ℤ), ∃ r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
      ∃ γ ∈ CongruenceSubgroup.Gamma0 N, σ = γ * (Quotient.out r)⁻¹ := by
    intro σ
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) σ⁻¹
    refine ⟨(QuotientGroup.mk σ⁻¹ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N), h, h.2, ?_⟩
    rw [show (Quotient.out (QuotientGroup.mk σ⁻¹ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)) =
      σ⁻¹ * h from hh]
    group
  -- the bound
  intro T
  set T' : ℝ := max T 1 with hT'
  obtain ⟨G, hG, hG0, P, hP, hGb⟩ :=
    exists_norm_cuspSeries_le (k := k) hN0 hZd hZb hCd hCb 1 (le_max_right T 1)
  have : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) := Fintype.ofFinite _
  choose C hC1 hCb' using fun r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N =>
    exists_im_smul_bound (Quotient.out r)⁻¹
  set Cs : ℝ := ∑ r, C r with hCs
  obtain ⟨A₀, hA₀, hA⟩ := hG.to_exp_rpow
  set e : ℝ := (2 * (k : ℝ) - 1) / 4 with he
  have he1 : 0 < e := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [he]; linarith
  have he0 : 0 ≤ e := he1.le
  set A : ℝ := max A₀ (P + e) with hAdef
  obtain ⟨B₀, hB₀, hB⟩ := hA A (le_max_left _ _)
  refine ⟨A, B₀ * Cs ^ (P + e) * 2 ^ A, fun s hs σ τ hτ => ?_⟩
  have hsT : |s.re| ≤ T' := hs.trans (le_max_left _ _)
  have hy : 0 < τ.im := τ.im_pos
  have hy2 : 1 / 2 ≤ τ.im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    nlinarith
  obtain ⟨r, γ, hγ, rfl⟩ := hdecomp σ
  set g : SL(2, ℤ) := (Quotient.out r)⁻¹ with hg
  have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 ((Int.natCast_dvd_natCast.2 hN).trans h)
  -- reduction from `γ g τ` to `g τ`
  have step1 : ‖E s ((γ * g) • τ)‖ * ((γ * g) • τ).im ^ e =
      ‖E s (g • τ)‖ * (g • τ).im ^ e := by
    rw [mul_smul, hE_gamma γ hγ s _, norm_mul, norm_zpow, Complex.norm_conj,
      norm_shimuraJ hγ4, im_smul_eq' γ]
    exact norm_rpow_mul_div_normSq_rpow (denom_ne_zero' γ _) _ (g • τ).im_pos k
  rw [step1]
  -- the bound at `g τ` from the expansion at `∞`
  obtain ⟨hb1, hb2⟩ := hCb' r τ hτ
  have hy' : 0 < (g • τ).im := (g • τ).im_pos
  have hCr : C r ≤ Cs :=
    Finset.single_le_sum (f := C) (fun r _ => by linarith [hC1 r]) (Finset.mem_univ r)
  have hGB := hB s hsT
  have hG' := hG0 s
  have hyA : τ.im ^ (P + e) ≤ 2 ^ A * τ.im ^ A := by
    calc τ.im ^ (P + e) ≤ (2 * τ.im) ^ (P + e) :=
          Real.rpow_le_rpow hy.le (by linarith) (by linarith)
      _ ≤ (2 * τ.im) ^ A :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      _ = 2 ^ A * τ.im ^ A := Real.mul_rpow (by norm_num) hy.le
  have h1 : ((g • τ).im + (g • τ).im⁻¹) ^ P ≤ (Cs * τ.im) ^ P :=
    Real.rpow_le_rpow (by positivity) (hb1.trans (mul_le_mul_of_nonneg_right hCr hy.le)) hP
  have h2 : (g • τ).im ^ e ≤ (Cs * τ.im) ^ e :=
    Real.rpow_le_rpow hy'.le (hb2.trans (mul_le_mul_of_nonneg_right hCr hy.le)) he0
  have hCs0 : 0 ≤ Cs := le_trans (by linarith [hC1 r]) hCr
  calc ‖E s (g • τ)‖ * (g • τ).im ^ e
      ≤ G s * ((g • τ).im + (g • τ).im⁻¹) ^ P * (g • τ).im ^ e :=
        mul_le_mul_of_nonneg_right (hGb s hsT _) (Real.rpow_nonneg hy'.le _)
    _ ≤ G s * (Cs * τ.im) ^ P * (Cs * τ.im) ^ e := by gcongr
    _ = G s * Cs ^ (P + e) * τ.im ^ (P + e) := by
        rw [Real.mul_rpow hCs0 hy.le, Real.mul_rpow hCs0 hy.le, Real.rpow_add' hCs0
          (ne_of_gt (by linarith)), Real.rpow_add hy]
        ring
    _ ≤ (B₀ * Real.exp (‖s‖ ^ A)) * Cs ^ (P + e) * (2 ^ A * τ.im ^ A) := by
        gcongr
    _ = B₀ * Cs ^ (P + e) * 2 ^ A * Real.exp (‖s‖ ^ A) * τ.im ^ A := by ring


end AnalyticRankExpDecay.Shimura

end

end
