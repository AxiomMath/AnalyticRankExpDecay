module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign

public import AnalyticRankExpDecay.Twists.AtkinLi.AtkinLehner
public import AnalyticRankExpDecay.Twists.AtkinLi.NewformCoefficients

import AnalyticRankExpDecay.Twists.AtkinLi.CoefficientAlgebra
import AnalyticRankExpDecay.Twists.AtkinLi.PrimeCharacter
import AnalyticRankExpDecay.Twists.AtkinLi.Reduction
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Local

/-!
# The core of Atkin–Li: a ramified quadratic twist of a `p`-unramified newform

Let `g` have level `N` with `p ∤ N`, and `D` fundamental with `|D| = q = p^a`, `a ≥ 1`. Then the
level `R` of `h = (g ⊗ χ_D)^new` satisfies `v_p(R) ≥ 2a`.

The twist `F = g ⊗ ψ_D` (level `L = N q²`) is a combination of level raises `V_d h` with
`d R ∣ L`, and `F ∣ W = C F` for an Atkin–Lehner matrix `W` of level `L` for `q²`
(`twist_slash_atkinLehnerGL`). Moving `W` past each `V_d` (TauCeti's
`exists_scaleGL_mul_atkinLehnerGL`) turns `V_{p^j d₂} h` into `μ_j V_{p^{m-j} d₂} h`, with
`m = 2a - v_p(R)` and `μ_j = κ p^{-j} p^{(m-j)(k-1)}`, `κ ≠ 0` the Atkin–Lehner eigenvalue of `h`
at `p^{v_p(R)}`. Read on `q`-expansions, with `a_F(pn) = 0` and `a_F(1) = 1`, this is impossible
for `m ≥ 1` (`false_of_seqV_relations`).

## Main results

* `slash_atkinLehnerGL_newform`: a newform of trivial nebentypus is an eigenvector of every
  Atkin–Lehner matrix for an exact divisor of its level.
* `levelRaise_slash_twistAL`: `W_{q²}` on one level raise `V_{p^j d₂} h`.
* `two_mul_le_padicValNat_level_primitiveTwist`: `v_p(q_{(g ⊗ χ_D)^new}) ≥ 2 v_p(D)` when
  `p ∤ q_g` and `|D| = p^a`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243, Theorem 3.1.
-/

@[expose] public section

open UpperHalfPlane TauCeti Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped ModularForm TauCeti.ExactDivisor

namespace AnalyticRankExpDecay

open HeckeRing.GL2

/-! ### The Atkin–Lehner eigenvalue of a newform of trivial nebentypus -/

/-- For a newform `F` of trivial nebentypus, an exact divisor `Q ∥ N` and any Atkin–Lehner matrix
`W` for `Q`, `F ∣[k] W = (ν_Q⁻¹ ε_Q) • F`, where `ν_Q` is the normalizer and `ε_Q = ±1`. -/
theorem slash_atkinLehnerGL_newform {N : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) (hχ : F.χ = 1)
    {Q : ℕ} (h : Q ∥ N) {W : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (hW : IsAtkinLehnerMatrix N Q W) :
    ⇑F.toCuspForm ∣[k] atkinLehnerGL hQ hW =
      ((atkinLehnerNormalizer Q k)⁻¹ * F.atkinLehnerSign hχ h) • ⇑F.toCuspForm := by
  have hS := F.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ h
  have hS' := congrArg DFunLike.coe hS
  rw [h.coe_normalizedAtkinLehnerOperatorCusp, FunLike.coe_smul,
    F.coe_toCuspFormGamma0] at hS'
  have hc := atkinLehnerOperatorCusp_congr h.pos (h.dvd) (isAtkinLehnerMatrix_atkinLehnerMatrix h)
    hW (F.toCuspFormGamma0 hχ)
  have hc' := congrArg DFunLike.coe hc
  rw [coe_atkinLehnerOperatorCusp, coe_atkinLehnerOperatorCusp, F.coe_toCuspFormGamma0] at hc'
  have hν := atkinLehnerNormalizer_ne_zero h.ne_zero k
  rw [← hc']
  have h2 := congrArg (fun x => (atkinLehnerNormalizer Q k)⁻¹ • x) hS'
  simp only [smul_smul, inv_mul_cancel₀ hν, one_smul] at h2
  rw [h2]

/-! ### Moving `W_{q²}` past one level raise of the twist -/

section Generator

variable (g : HolomorphicNewform) {D : ℤ} (hD : IsFundamental D) [NeZero D.natAbs]

/-- The Atkin–Lehner eigenvalue of `(g ⊗ χ_D)^new` at the `p`-part of its level. -/
noncomputable def twistALEigen (p : ℕ) : ℂ :=
  (atkinLehnerNormalizer
      (p ^ ((toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD)).factorization p)
      (g.k : ℤ))⁻¹ *
    (tcTwist g hD).atkinLehnerSign (tcTwist_χ g hD)
      (Nat.isExactDivisor_primePow (N := (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD))
        (p := p))

theorem twistALEigen_ne_zero (p : ℕ) : twistALEigen g hD p ≠ 0 := by
  unfold twistALEigen
  refine mul_ne_zero (inv_ne_zero (atkinLehnerNormalizer_ne_zero
    (Nat.isExactDivisor_primePow (N := (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD))
      (p := p)).ne_zero _)) ?_
  rcases (tcTwist g hD).atkinLehnerSign_eq_one_or_neg_one (tcTwist_χ g hD)
    (Nat.isExactDivisor_primePow (N := (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD))
      (p := p)) with h | h <;> rw [h] <;> norm_num

/-- **`W_{q²}` on one level raise `V_{p^j d₂} h`**: it is `μ_j V_{p^{m-j} d₂} h`. -/
theorem levelRaise_slash_twistAL {p a : ℕ} (hp : p.Prime) (hDa : D.natAbs = p ^ a) (hpg : ¬ p ∣ g.q)
    {y w : ℤ} (hyw : (D.natAbs : ℤ) ^ 2 * w - g.q * y = 1)
    (X : CuspForm ((CongruenceSubgroup.Gamma1 (g.q * D.natAbs * D.natAbs)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) (g.k : ℤ))
    (hX : ∃ (d : ℕ) (_ : NeZero d)
      (h : d * (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD) ∣
        g.q * D.natAbs * D.natAbs),
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
        (tcTwist g hD).toCuspForm = X) :
    ∃ (j d₂ : ℕ) (G : CuspForm ((CongruenceSubgroup.Gamma1 (g.q * D.natAbs * D.natAbs)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) (g.k : ℤ)),
      j ≤ 2 * a - ((toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD)).factorization p ∧
      ¬ p ∣ d₂ ∧
      (∀ n, (qExpansion 1 ⇑X).coeff n =
        seqV (p ^ j * d₂) (fun m => (qExpansion 1 ⇑(tcTwist g hD).toCuspForm).coeff m) n) ∧
      ⇑X ∣[(g.k : ℤ)] atkinLehnerGL (Nat.mul_pos (NeZero.pos D.natAbs) (NeZero.pos D.natAbs))
          (isAtkinLehnerMatrix_twistALMatrix hyw) =
        (twistALEigen g hD p * ((p : ℂ) ^ j)⁻¹ * (p : ℂ) ^ ((2 * a -
          ((toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD)).factorization p - j) *
            (g.k - 1))) • ⇑G ∧
      (∀ n, (qExpansion 1 ⇑G).coeff n =
        seqV (p ^ (2 * a -
            ((toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD)).factorization p - j) * d₂)
          (fun m => (qExpansion 1 ⇑(tcTwist g hD).toCuspForm).coeff m) n) := by
  set R := (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD) with hRdef
  set b := R.factorization p with hbdef
  set T := tcTwist g hD
  obtain ⟨d, _, hdR, rfl⟩ := hX
  obtain ⟨j, d₂, hpd₂, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne d) p hp.ne_one
  set R' := R / p ^ b with hR'def
  have hRR : p ^ b * R' = R := Nat.ordProj_mul_ordCompl_eq_self R p
  have hR0 : R ≠ 0 := NeZero.ne R
  have hpR' : ¬ p ∣ R' := Nat.not_dvd_ordCompl hp hR0
  have hd₂0 : d₂ ≠ 0 := fun h => hpd₂ (h ▸ dvd_zero p)
  have hR'0 : R' ≠ 0 := fun h => hpR' (h ▸ dvd_zero p)
  have hq0 : D.natAbs ≠ 0 := NeZero.ne _
  have hN0 : g.q ≠ 0 := NeZero.ne _
  -- the `p`-adic bound `j + b ≤ 2a`
  have hjb : j + b ≤ 2 * a := by
    have h1 := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hd₂0) hR0)
      (mul_ne_zero (mul_ne_zero hN0 hq0) hq0)).mpr hdR p
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hd₂0) hR0,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd₂0,
      Nat.factorization_mul (mul_ne_zero hN0 hq0) hq0, Nat.factorization_mul hN0 hq0, hDa,
      Nat.Prime.factorization_pow hp] at h1
    simp only [Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpd₂,
      Nat.factorization_eq_zero_of_not_dvd hpg] at h1
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at h1
    omega
  -- the prime-to-`p` part divides `q_g`
  have hd₂R' : d₂ * R' ∣ g.q := by
    have h1 : d₂ * R' ∣ g.q * p ^ (2 * a) := by
      have : d₂ * R' ∣ p ^ j * d₂ * R := by rw [← hRR]; exact ⟨p ^ j * p ^ b, by ring⟩
      refine this.trans (hdR.trans ⟨1, ?_⟩)
      rw [hDa, mul_one, mul_assoc, ← pow_add, two_mul]
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    exact Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd₂),
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpR')⟩)
  obtain ⟨e₂, he₂⟩ := hd₂R'
  set m := 2 * a - b with hm
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (m - j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero d₂ := ⟨hd₂0⟩
  have hQ₁ : 0 < p ^ b := pow_pos hp.pos b
  have hQd : D.natAbs * D.natAbs = p ^ j * p ^ (m - j) * p ^ b := by
    rw [hDa, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hN : g.q * D.natAbs * D.natAbs = D.natAbs * D.natAbs * (d₂ * e₂ * R') := by
    rw [he₂]; ring
  have hQ := Nat.mul_pos (NeZero.pos D.natAbs) (NeZero.pos D.natAbs)
  obtain ⟨W', hW', hmul⟩ := (isAtkinLehnerMatrix_twistALMatrix hyw).exists_scaleGL_mul_atkinLehnerGL
    (d₁ := p ^ j) (e₁ := p ^ (m - j)) (d₂ := d₂) (e₂ := e₂) (M' := R') hQ hQ₁ hQd hN
  have hW'' : IsAtkinLehnerMatrix R (p ^ b) W' := by rw [← hRR]; exact hW'
  have hGL : atkinLehnerGL hQ₁ hW' = atkinLehnerGL hQ₁ hW'' :=
    Units.ext (by rw [coe_atkinLehnerGL, coe_atkinLehnerGL])
  have hTW := slash_atkinLehnerGL_newform T (tcTwist_χ g hD) (Q := p ^ b)
    (Nat.isExactDivisor_primePow (N := R) (p := p)) hQ₁ hW''
  have he : p ^ (m - j) * d₂ * R ∣ g.q * D.natAbs * D.natAbs :=
    levelRaise_e_mul_M_dvd hQd hN hRR.symm rfl
  refine ⟨j, d₂, CuspForm.levelRaise (p ^ (m - j) * d₂) (Gamma1_map_le_conjAct_scaleGL_of_dvd he)
    T.toCuspForm, by omega, hpd₂, fun n => ?_, ?_, fun n => ?_⟩
  · rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
    rfl
  · have hsl := (isAtkinLehnerMatrix_twistALMatrix hyw).smul_slash_scaleGL_slash_atkinLehnerGL
      (k := (g.k : ℤ)) hQ hQ₁ hW' hmul ⇑T.toCuspForm
    rw [CuspForm.coe_levelRaise, CuspForm.coe_levelRaise, hsl, hGL, hTW,
      ModularForm.smul_slash_of_det_pos _ val_det_scaleGL_pos, smul_smul, smul_smul, smul_smul]
    congr 1
    have hk : (g.k : ℤ) - 1 = ((g.k - 1 : ℕ) : ℤ) := by have := g.two_le_k; omega
    unfold twistALEigen
    rw [hk, zpow_natCast]
    simp only [Nat.cast_pow]
    rw [← pow_mul]
    ring
  · rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
    rfl

end Generator

/-! ### The core theorem -/

/-- **Atkin–Li, ramified quadratic twist of a `p`-unramified newform**: if `p ∤ q_g` and `D` is
fundamental with `|D| = p^a`, `a ≥ 1`, then `2a ≤ v_p(q_{(g ⊗ χ_D)^new})`. -/
theorem two_mul_le_padicValNat_level_primitiveTwist (g : HolomorphicNewform) (D : ℤ)
    (hD : IsFundamental D) (p a : ℕ) (hp : p.Prime) (hDa : D.natAbs = p ^ a) (ha : 1 ≤ a)
    (hpg : ¬ p ∣ level g) : 2 * a ≤ padicValNat p (level (primitiveTwist g D)) := by
  have : NeZero D.natAbs := ⟨natAbs_ne_zero_of_isFundamental hD⟩
  rw [padicValNat_eq_factorization _ hp, level, primitiveTwist_q g hD]
  set R := (toNewform g).primitiveTwistLevel (kroneckerCharAbs D hD) with hRdef
  set b := R.factorization p with hbdef
  by_contra hlt
  push Not at hlt
  have hpg' : ¬ p ∣ g.q := hpg
  set ψ := kroneckerCharAbs D hD with hψ
  set T := tcTwist g hD
  set h := primitiveTwist g D with hh
  have hcop : Nat.Coprime g.q D.natAbs := by
    rw [hDa]
    exact Nat.Coprime.pow_right a
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpg'))
  obtain ⟨y, w, hyw⟩ := exists_twistAL_bezout hcop
  have hprim := kroneckerCharAbs_isPrimitive hD hp hDa ha
  -- the coefficients of the twist newform
  set A : ℕ → ℂ := fun n => (qExpansion 1 ⇑h.f).coeff n with hAdef
  have hAT : (fun n => (qExpansion 1 ⇑T.toCuspForm).coeff n) = A := by
    funext n
    change _ = (qExpansion 1 ⇑(primitiveTwist g D).f).coeff n
    rw [coe_primitiveTwist_f g hD]
  have hq : h.q = R := primitiveTwist_q g hD
  have hk : h.k = g.k := k_primitiveTwist g _
  have hbq : h.q.factorization p = b := by rw [hq]
  -- the span decomposition and the Atkin–Lehner relation
  have hspan := twist_mem_span_levelRaise g hD
  obtain ⟨r, c, G, hsum⟩ := Submodule.mem_span_set'.mp hspan
  choose j d₂ G' hj hd₂ hcX hsl hcG using
    fun i => levelRaise_slash_twistAL g hD hp hDa hpg' hyw (G i) (G i).2
  set F := CuspForm.twist ψ (dvd_mul_mul_self_left g.q D.natAbs)
    (dvd_mul_mul_self_right g.q D.natAbs) (toNewform g).toCuspForm with hFdef
  set C := ((D.natAbs : ℂ) ^ ((g.k : ℤ) - 2) * ψ ((y : ZMod D.natAbs) * g.q))
  set κ := twistALEigen g hD p
  set m := 2 * a - b with hm
  have hWF := twist_slash_atkinLehnerGL g hD hprim hyw
  have hFfun : ⇑F = ∑ i, c i • ⇑(G i).1 := by
    rw [← hsum]
    simp [FunLike.coe_sum, FunLike.coe_smul]
  have hident : C • F = ∑ i, (c i * (κ * ((p : ℂ) ^ j i)⁻¹ *
      (p : ℂ) ^ ((m - j i) * (g.k - 1)))) • G' i := by
    refine DFunLike.coe_injective ?_
    simp only [FunLike.coe_sum, FunLike.coe_smul]
    rw [← hWF, hFfun, SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModularForm.smul_slash_of_det_pos _ (val_det_atkinLehnerGL_pos _ _), hsl i, smul_smul]
  -- the coefficient sequence of the twist
  set s : ℕ → ℂ := fun n => (qExpansion 1 ⇑F).coeff n with hsdef
  have hs : ∀ n, s n = ∑ i, c i * seqV (p ^ j i * d₂ i) A n := by
    intro n
    simp only [hsdef]
    rw [← coeffLin_apply, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, coeffLin_apply, hcX i, hAT, smul_eq_mul]
  have hWs : ∀ n, C * s n = ∑ i, c i * (κ * ((p : ℂ) ^ j i)⁻¹ *
      (p : ℂ) ^ ((m - j i) * (g.k - 1))) * seqV (p ^ (m - j i) * d₂ i) A n := by
    intro n
    simp only [hsdef]
    rw [← coeffLin_apply, ← smul_eq_mul, ← map_smul, hident, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, coeffLin_apply, hcG i, hAT, smul_eq_mul]
  have hs1 : s 1 = 1 := by
    simp only [hsdef, hFdef]
    rw [CuspForm.qExpansion_twist_coeff, (toNewform g).isNorm, Nat.cast_one, map_one, mul_one]
  have hsp : ∀ n, s (p * n) = 0 := by
    intro n
    simp only [hsdef, hFdef]
    rw [CuspForm.qExpansion_twist_coeff]
    have : ψ ((p * n : ℕ) : ZMod D.natAbs) = 0 := by
      refine MulChar.map_nonunit _ fun hu => ?_
      rw [ZMod.isUnit_iff_coprime] at hu
      have hpq : p ∣ D.natAbs := by rw [hDa]; exact dvd_pow_self p (by omega)
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp
        (Nat.Coprime.coprime_dvd_left (dvd_mul_right p n) hu) hpq
    rw [this, zero_mul]
  exact false_of_seqV_relations p hp g.k g.two_le_k b m (by omega) (fun hb0 => by omega) A
    
    (fun i n hn => coeff_pow_mul_of_not_dvd h hp i hn)
    (fun hb0 n => by
      have hpq : ¬ p ∣ h.q := fun hd => by
        have := Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne _) hd
        omega
      have := coeff_prime_mul_of_not_dvd_level h hp hpq n
      rw [show (p : ℂ) ^ (h.k - 1) = (p : ℂ) ^ (g.k - 1) by rw [hk]] at this
      exact this)
    (fun hb1 n => qExpansion_coeff_prime_mul_of_dvd h hp
      (Nat.dvd_of_factorization_pos (by omega)) n)
    (fun hb1 => by
      have := coeff_prime_sq_of_factorization_eq_one h hp (by omega)
      rw [show (p : ℂ) ^ (h.k - 2) = (p : ℂ) ^ (g.k - 2) by rw [hk]] at this
      exact this)
    (fun hb2 => coeff_prime_eq_zero_of_two_le_factorization h hp (by omega))
    j d₂ hj hd₂ c s hs hs1 hsp C κ (twistALEigen_ne_zero g hD p) hWs

end AnalyticRankExpDecay

end
