module

public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

public import AnalyticRankExpDecay.Twists.Primitive.Newform

import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

import AnalyticRankExpDecay.Twists.Discriminants

/-!
# The primitive twist at a prime not dividing `Δ`

Let `Δ` be fundamental, `ψ = ψ_Δ` the Kronecker character modulo `M = |Δ|`, `g` of level `N`, and
`h = (g ⊗ χ_Δ)^new`, of level `R` (TauCeti's `primitiveTwistLevel`). For a prime `p ∤ Δ`:

* **levels**: `R ∣ N M²` and, twisting back (`ψ⁻¹`), `N ∣ R M²`; so `v_p(R) = v_p(N)`.
* **eigenvalue**: `a_h(p) = ψ(p) a_g(p)`. For `p ∤ N` this is TauCeti's
  `qExpansion_coeff_primitiveTwist`. For `p ∣ N` the twisted form `F = g ⊗ ψ` (level `L = N M²`)
  lies in the span of the level raises `V_d h`, `d R ∣ L`
  (`Newform.mem_span_levelRaise_of_comp_unitsMap_eq`). Since `v_p(R) = v_p(N) = v_p(L)`, `p ∤ d`,
  and `a_h(p m) = a_h(p) a_h(m)` (`p ∣ R`), every `V_d h`, hence `F`, satisfies
  `a(p m) = a_h(p) a(m)`; at `m = 1` this reads `ψ(p) a_g(p) = a_h(p)`.

The companion statement at primes `p ∣ Δ`, `p ∤ q_g` is `primitiveTwist_prime_of_dvd`
(`AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel`).

## Main results

* `qExpansion_coeff_prime_mul_of_dvd`: `a(p m) = a(p) a(m)` for a prime `p` dividing the level.
* `factorization_primitiveTwistLevel`: `v_p(R) = v_p(N)` for `p ∤ Δ`.
* `qExpansion_coeff_tcTwist_prime_of_dvd`, `primitiveTwist_prime_of_not_dvd`: the eigenvalue at
  `p ∤ Δ`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open UpperHalfPlane TauCeti

open AnalyticRankExpDecay HeckeRing.GL2

/-! ### Coefficients of a newform at multiples of a bad prime -/

/-- For a prime `p ∣ q`, the Hecke coefficient formula at `p` is `a(m p)`. -/
theorem heckeCoeff_prime_of_dvd {q k p : ℕ} (hp : p.Prime) (hpq : p ∣ q) (a : ℕ → ℂ) (m : ℕ) :
    heckeCoeff q k p a m = a (m * p) := by
  unfold heckeCoeff
  have hset : (Nat.gcd m p).divisors.filter (fun d => Nat.Coprime d q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, hcop⟩
      rcases (Nat.dvd_prime hp).mp (hd.trans (Nat.gcd_dvd_right m p)) with h | h
      · exact h
      · subst h
        exact absurd (Nat.Coprime.coprime_dvd_right hpq hcop) (Nat.Prime.coprime_iff_not_dvd hp
          |>.not.mpr (not_not.mpr (dvd_refl _)))
    · rintro rfl
      exact ⟨⟨one_dvd _, Nat.gcd_ne_zero_right hp.ne_zero⟩, Nat.coprime_one_left q⟩
  rw [hset, Finset.sum_singleton]
  simp

/-- For a prime `p` dividing the level, `a(p m) = a(p) a(m)` for every `m`. -/
theorem qExpansion_coeff_prime_mul_of_dvd (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ h.q) (m : ℕ) :
    (qExpansion 1 ⇑h.f).coeff (p * m) =
      (qExpansion 1 ⇑h.f).coeff p * (qExpansion 1 ⇑h.f).coeff m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [qExpansion_coeff_zero_cuspSpace]
  have := heckeCoeff_eq_mul_of_isHeckeEigenform h.isEigen h.normalized hp.one_lt.le hm
  rw [heckeCoeff_prime_of_dvd hp hpq] at this
  rw [mul_comm p m, this]

/-! ### The levels -/

section

variable (g : HolomorphicNewform) {Δ : ℤ} (hΔ : IsFundamental Δ) [NeZero Δ.natAbs]

/-- `v_p(N M²) = v_p(N)` for `p ∤ M`. -/
theorem factorization_mul_mul_self_of_not_dvd {N M p : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hpM : ¬ p ∣ M) :
    (N * M * M).factorization p = N.factorization p := by
  have hM0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
  rw [Nat.factorization_mul (mul_ne_zero hN hM) hM, Nat.factorization_mul hN hM]
  simp [hM0]

/-- `v_p(R) = v_p(N)` for the level `R` of TauCeti's twist and `p ∤ |Δ|`. -/
theorem factorization_primitiveTwistLevel {p : ℕ} (hpM : ¬ p ∣ Δ.natAbs) :
    ((toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ)).factorization p =
      g.q.factorization p := by
  set ψ := kroneckerCharAbs Δ hΔ
  set R := (toNewform g).primitiveTwistLevel ψ
  have hR0 : R ≠ 0 := NeZero.ne R
  have hN0 : g.q ≠ 0 := NeZero.ne g.q
  have hM0 : Δ.natAbs ≠ 0 := NeZero.ne _
  have h1 : R ∣ g.q * Δ.natAbs * Δ.natAbs := primitiveTwistLevel_dvd_mul g hΔ
  have h2 : g.q ∣ R * Δ.natAbs * Δ.natAbs := by
    have := (tcTwist g hΔ).primitiveTwistLevel_dvd ψ⁻¹ (dvd_mul_mul_self_left R Δ.natAbs)
      (dvd_mul_mul_self_right R Δ.natAbs)
    rwa [(toNewform g).primitiveTwistLevel_primitiveTwist_inv] at this
  have e1 := (Nat.factorization_le_iff_dvd hR0 (by positivity)).mpr h1 p
  have e2 := (Nat.factorization_le_iff_dvd hN0 (by positivity)).mpr h2 p
  rw [factorization_mul_mul_self_of_not_dvd hN0 hM0 hpM] at e1
  rw [factorization_mul_mul_self_of_not_dvd hR0 hM0 hpM] at e2
  omega

/-! ### The eigenvalue -/

/-- The `n`-th `q`-expansion coefficient, as a linear functional on `S_k(Γ₁(L))`. -/
noncomputable def coeffLin (L : ℕ) (k : ℤ) (n : ℕ) :
    CuspForm ((CongruenceSubgroup.Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp ((ModularForm.qExpansionLinearMap (h := 1) one_pos
    (one_mem_strictPeriods_Gamma1_map L) k).comp CuspForm.toModularFormₗ)

theorem coeffLin_apply {L : ℕ} {k : ℤ} (n : ℕ)
    (G : CuspForm ((CongruenceSubgroup.Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    coeffLin L k n G = (qExpansion 1 ⇑G).coeff n := by
  simp only [coeffLin, LinearMap.comp_apply, ModularForm.qExpansionLinearMap_apply,
    CuspForm.toModularFormₗ_eq_coe, ModularFormClass.coe_modularForm]

/-- The twist `g ⊗ ψ_Δ` (level `L = q_g |Δ|²`) lies in the span of the level raises `V_d T` of
TauCeti's primitive twist `T`, `d R ∣ L`. -/
theorem twist_mem_span_levelRaise :
    CuspForm.twist (kroneckerCharAbs Δ hΔ) (dvd_mul_mul_self_left g.q Δ.natAbs)
        (dvd_mul_mul_self_right g.q Δ.natAbs) (toNewform g).toCuspForm ∈
      Submodule.span ℂ {G : CuspForm ((CongruenceSubgroup.Gamma1 (g.q * Δ.natAbs * Δ.natAbs)).map
          (Matrix.SpecialLinearGroup.mapGL ℝ)) (g.k : ℤ) |
        ∃ (d : ℕ) (_ : NeZero d)
          (h : d * (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) ∣
            g.q * Δ.natAbs * Δ.natAbs),
          CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
            (tcTwist g hΔ).toCuspForm = G} := by
  have hNL : g.q * Δ.natAbs ∣ (g.q * Δ.natAbs * Δ.natAbs) := dvd_mul_mul_self_left _ _
  have hML : Δ.natAbs * Δ.natAbs ∣ (g.q * Δ.natAbs * Δ.natAbs) := dvd_mul_mul_self_right _ _
  have : NeZero (g.q * Δ.natAbs * Δ.natAbs) := ⟨by simp [NeZero.ne g.q, NeZero.ne Δ.natAbs]⟩
  have hR := primitiveTwistLevel_dvd_mul g hΔ
  have hFχ := CuspForm.twist_mem_cuspFormCharSpace (kroneckerCharAbs Δ hΔ) hNL hML
    (toNewform g).mem_charSpace
  have hTχ := (toNewform g).primitiveTwist_χ_comp_unitsMap (kroneckerCharAbs Δ hΔ) hR
    (dvd_of_mul_right_dvd hNL)
    (dvd_of_mul_left_dvd hML)
  exact Newform.mem_span_levelRaise_of_comp_unitsMap_eq (tcTwist g hΔ) hR hTχ hFχ (by
    intro p' hp' hpL'
    have hpN' : p'.Coprime g.q := hpL'.coprime_dvd_right (dvd_of_mul_right_dvd hNL)
    have hpM' : p'.Coprime Δ.natAbs := hpL'.coprime_dvd_right (dvd_of_mul_left_dvd hML)
    rw [CuspForm.heckeTCuspNat_twist_eq_smul (kroneckerCharAbs Δ hΔ) hNL hML
      (toNewform g).mem_charSpace hp' hpL'
      ((toNewform g).heckeTCuspNat_eq_eigenvalue_smul hp' hpN')]
    congr 1
    rw [← (toNewform g).qExpansion_coeff_eq_eigenvalue ⟨p', hp'.pos⟩ hpN',
      ← (tcTwist g hΔ).qExpansion_coeff_eq_eigenvalue ⟨p', hp'.pos⟩ (hpL'.coprime_dvd_right hR)]
    exact ((toNewform g).qExpansion_coeff_primitiveTwist (kroneckerCharAbs Δ hΔ) hp' hpN'
      hpM').symm)

/-- At a prime `p ∤ Δ` dividing the level, `a_p(g ⊗ χ_Δ)^new = ψ_Δ(p) a_p(g)`. -/
theorem qExpansion_coeff_tcTwist_prime_of_dvd {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ Δ.natAbs)
    (hpN : p ∣ g.q) :
    (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff p =
      kroneckerCharAbs Δ hΔ p * (qExpansion 1 ⇑(toNewform g).toCuspForm).coeff p := by
  have hNL : g.q * Δ.natAbs ∣ (g.q * Δ.natAbs * Δ.natAbs) := dvd_mul_mul_self_left _ _
  have hML : Δ.natAbs * Δ.natAbs ∣ (g.q * Δ.natAbs * Δ.natAbs) := dvd_mul_mul_self_right _ _
  have hspan := twist_mem_span_levelRaise g hΔ
  -- `p` divides the level `R` of the twist, and no `d` with `d R ∣ (g.q * Δ.natAbs * Δ.natAbs)`
  have hvR := factorization_primitiveTwistLevel g hΔ hpM
  have hpR : p ∣ (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) := by
    have h1 : 0 < g.q.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne g.q) hpN
    exact Nat.dvd_of_factorization_pos (by omega)
  have hvL : (g.q * Δ.natAbs * Δ.natAbs).factorization p = g.q.factorization p :=
    factorization_mul_mul_self_of_not_dvd (NeZero.ne g.q) (NeZero.ne Δ.natAbs) hpM
  -- the coefficient relation of the twist `(tcTwist g hΔ)`
  set c := (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff p
  have hT : ∀ m, (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff (p * m) =
      c * (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff m := by
    intro m
    have hq : (primitiveTwist g Δ).q =
        (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) := primitiveTwist_q g hΔ
    have := qExpansion_coeff_prime_mul_of_dvd (primitiveTwist g Δ) hp (hq ▸ hpR) m
    rwa [coe_primitiveTwist_f g hΔ] at this
  generalize hFdef : CuspForm.twist (kroneckerCharAbs Δ hΔ) hNL hML (toNewform g).toCuspForm = F
    at hspan
  have key : ∀ n, coeffLin (g.q * Δ.natAbs * Δ.natAbs) (g.k : ℤ) (p * n) F =
      c * coeffLin (g.q * Δ.natAbs * Δ.natAbs) (g.k : ℤ) n F := by
    clear hFdef
    induction hspan using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨d, _, hdR, rfl⟩ := hG
      intro n
      have hd0 : d ≠ 0 := NeZero.ne d
      have hvd : d.factorization p = 0 := by
        have := (Nat.factorization_le_iff_dvd
          (mul_ne_zero hd0 (NeZero.ne ((toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ))))
          (NeZero.ne (g.q * Δ.natAbs * Δ.natAbs))).mpr hdR p
        rw [Nat.factorization_mul hd0
          (NeZero.ne ((toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ)))] at this
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      have hpd : ¬ p ∣ d := by
        intro h
        have := Nat.Prime.factorization_pos_of_dvd hp hd0 h
        omega
      have hdp : d.Coprime p := (Nat.Prime.coprime_iff_not_dvd hp |>.mpr hpd).symm
      rw [coeffLin_apply, coeffLin_apply,
        CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _),
        CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
      by_cases hdn : d ∣ n
      · rw [ite_eq_left (hdn.mul_left p), ite_eq_left hdn, Nat.mul_div_assoc p hdn, hT]
      · rw [ite_eq_right (fun h => hdn ((Nat.Coprime.dvd_mul_left hdp).mp h)), ite_eq_right hdn,
          mul_zero]
    | zero => intro n; simp
    | add x y _ _ hx hy => intro n; rw [map_add, map_add, hx, hy, mul_add]
    | smul a x _ hx => intro n; rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]; ring
  have h1 := key 1
  subst hFdef
  rw [coeffLin_apply, coeffLin_apply, CuspForm.qExpansion_twist_coeff,
    CuspForm.qExpansion_twist_coeff, mul_one, (toNewform g).isNorm, Nat.cast_one, map_one, mul_one,
    mul_one] at h1
  exact h1.symm

end

/-- For fundamental `Δ` and a prime `p ∤ Δ`, `λ_{(g ⊗ χ_Δ)^new}(p) = λ_g(p) χ_Δ(p)` and
`v_p(q_{(g ⊗ χ_Δ)^new}) = v_p(q_g)` (Atkin–Li 1978; Iwaniec–Kowalski, Chapter 5). -/
theorem primitiveTwist_prime_of_not_dvd (g : HolomorphicNewform) (Δ : ℤ) (hΔ : IsFundamental Δ)
    (p : ℕ) (hp : p.Prime) (hpΔ : ¬ (p : ℤ) ∣ Δ) :
    ((normalizedHeckeCoeff (primitiveTwist g Δ) p : ℝ) : ℂ) =
        ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter Δ (p : ℤ) ∧
      padicValNat p (level (primitiveTwist g Δ)) = padicValNat p (level g) := by
  have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
  have hpM : ¬ p ∣ Δ.natAbs := fun h => hpΔ (Int.natCast_dvd.mpr h)
  refine ⟨(normalizedHeckeCoeff_eq_iff g (primitiveTwist g Δ) (k_primitiveTwist g _) Δ hp).mpr
    ?_, ?_⟩
  · rw [coe_primitiveTwist_f g hΔ, ← kroneckerCharAbs_natCast hΔ p, ← qExpansion_toNewform]
    by_cases hpN : p ∣ g.q
    · exact qExpansion_coeff_tcTwist_prime_of_dvd g hΔ hp hpM hpN
    · exact (toNewform g).qExpansion_coeff_primitiveTwist _ hp
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  · rw [level, level, primitiveTwist_q g hΔ, Nat.padicValNat_def,
      Nat.padicValNat_def]
    exact (Nat.factorization_def _ hp).symm.trans
      ((factorization_primitiveTwistLevel g hΔ hpM).trans (Nat.factorization_def _ hp))

end AnalyticRankExpDecay
