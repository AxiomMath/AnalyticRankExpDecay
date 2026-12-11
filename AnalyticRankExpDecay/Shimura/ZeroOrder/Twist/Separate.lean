module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Separate
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Setup

import Mathlib.Data.FunLike.Fintype

import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Count
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.CRT
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Cells
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Edge
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Expand
import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.Term
import Mathlib.Tactic.TypeStar

/-!
# Separation at a squareful prime

Let `p² ∣ q`, `q = p^a M`. The cusp coefficient array has the product form
`β(p^b c', p^e n') = F(b, e) · Ψ(c', n')` with
`Ψ(c', n') = ∑_{Y ∈ X_M(c')} |newformCuspCoeff S Y n'|²` (`exists_beta_formula`), hence `p`
separates `β`. The cusp sum is a sum over `SL₂(ℤ/q)` (`Local.Exact.sum_slashCoeffMod_eq`), split
into `p`- and `M`-coordinates (`sum_slashCoeffMod_split`), and the `p`-sum reduces to cell
representatives (`sum_pCell_pos`, `sum_pCell_zero`). The edge cells are `slashCoeff_cell_top` and
`exists_slashCoeff_cell_zero`; at the middle cells, `slashCoeff_cell` and `term_formula` write the
coefficient as a character sum times `newformCuspCoeff S (conjD (w e) ([[1, p^b u], [0, 1]] Y)) n'`,
and Plancherel for Dirichlet characters, `∑_u |∑_χ χ(-u) c_χ|² = φ(p^{a-b}) ∑_χ |c_χ|²`, makes the
sum over `u` independent of `(c', n')`.

## Main results

* `exists_beta_formula`: the product formula for `β` at the prime of a `Setup`.
* `primeSeparates_of_sq_dvd`: every prime `p` with `p² ∣ q` separates the cusp coefficient array.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- `lowerUnip 0 = 1`. -/
private theorem lowerUnip_zero {R : Type*} [CommRing R] : lowerUnip (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnip]

open Classical in
/-- Orthogonality of Dirichlet characters over the units. -/
private theorem sum_units_char_mul_conj {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N) :
    ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (starRingEnd ℂ) (ψ (u : ZMod N)) =
      if χ = ψ then (N.totient : ℂ) else 0 := by
  have hconj : ∀ u : (ZMod N)ˣ, (starRingEnd ℂ) (ψ (u : ZMod N)) = ψ⁻¹ (u : ZMod N) := by
    intro u
    rw [MulChar.inv_apply_eq_inv']
    apply eq_inv_of_mul_eq_one_right
    rw [Complex.mul_conj', ψ.unit_norm_eq_one u]
    simp
  simp_rw [hconj, ← MulChar.mul_apply]
  split_ifs with h
  · subst h
    simp only [mul_inv_cancel, MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  · rw [Fintype.sum_of_injective (fun u : (ZMod N)ˣ => (u : ZMod N)) Units.val_injective _
      (fun a : ZMod N => (χ * ψ⁻¹) a)
      (fun a ha => MulChar.map_nonunit _ (fun hu => ha ⟨hu.unit, rfl⟩)) (fun _ => rfl)]
    exact MulChar.sum_eq_zero_of_ne_one (fun h' => h (mul_inv_eq_one.mp h'))

/-- Plancherel for Dirichlet characters: `∑_u |∑_χ χ(-u) d_χ|² = φ(N) ∑_χ |d_χ|²`. -/
private theorem plancherel {N : ℕ} [NeZero N] (d : DirichletCharacter ℂ N → ℂ) :
    ∑ u : (ZMod N)ˣ, ‖∑ χ : DirichletCharacter ℂ N, χ (-(u : ZMod N)) * d χ‖ ^ 2 =
      (N.totient : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖d χ‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have h1 : ∀ u : (ZMod N)ˣ, (∑ χ : DirichletCharacter ℂ N, χ (-(u : ZMod N)) * d χ) *
      (starRingEnd ℂ) (∑ χ : DirichletCharacter ℂ N, χ (-(u : ZMod N)) * d χ) =
      ∑ χ : DirichletCharacter ℂ N, ∑ ψ : DirichletCharacter ℂ N,
        (d χ * (starRingEnd ℂ) (d ψ)) *
          (χ ((-u : (ZMod N)ˣ) : ZMod N) * (starRingEnd ℂ) (ψ ((-u : (ZMod N)ˣ) : ZMod N))) := by
    intro u
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
    rw [Units.val_neg, map_mul]
    ring
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h2 : ∀ ψ : DirichletCharacter ℂ N,
      ∑ u : (ZMod N)ˣ, χ ((-u : (ZMod N)ˣ) : ZMod N) *
        (starRingEnd ℂ) (ψ ((-u : (ZMod N)ˣ) : ZMod N)) =
      if χ = ψ then (N.totient : ℂ) else 0 := by
    intro ψ
    exact (Fintype.sum_equiv (Equiv.neg (ZMod N)ˣ) _
      (fun v : (ZMod N)ˣ => χ (v : ZMod N) * (starRingEnd ℂ) (ψ (v : ZMod N)))
        (fun _ => rfl)).trans (sum_units_char_mul_conj χ ψ)
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The product formula** `β(p^b c', p^e n') = F(b, e) · Ψ(c', n')` at the prime of a `Setup`. -/
theorem exists_beta_formula :
    ∃ (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ), ∀ c : ℕ, c ∣ level g → ∀ n : ℕ, n ≠ 0 →
      Hecke.beta g c n = ((F (c.factorization S.p) (n.factorization S.p) *
        G (c / S.p ^ c.factorization S.p) (n / S.p ^ n.factorization S.p) : ℝ) : ℂ) := by
  have hp := S.hp
  have hq0 : g.q ≠ 0 := NeZero.ne g.q
  obtain ⟨κ, w0, hκ⟩ := exists_slashCoeff_cell_zero S
  obtain ⟨w, hw⟩ := term_formula S
  have hw' : ∀ (j : ℕ) (χ : DirichletCharacter ℂ (S.p ^ j)), ∃ (E : ℕ → ℂ) (ω : ℕ → ℂ),
      j < S.a → ((∀ n, ¬ S.p ∣ n → ‖ω n‖ = 1) ∧
        ∀ (Z : SL(2, ZMod S.M)) (σ : SL(2, ℤ)), IsMLift S Z σ →
          HasQExp ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ) g.q
            (fun n => if n = 0 then 0 else
              E (n.factorization S.p) * ω (n / S.p ^ n.factorization S.p) *
                newformCuspCoeff S (Hecke.conjD (w (n.factorization S.p)) Z)
                  (n / S.p ^ n.factorization S.p))) := by
    intro j χ
    by_cases hj : j < S.a
    · obtain ⟨E, ω, h1, h2⟩ := hw j χ hj
      exact ⟨E, ω, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose E ω hEω using hw'
  set K : ℝ := (Local.Exact.cardH g : ℝ) with hK_def
  have hK : K ≠ 0 := Nat.cast_ne_zero.mpr (Local.Exact.cardH_pos g).ne'
  let Ψ : ℕ → ℕ → ℝ := fun c' n' => ∑ Y ∈ mCell S c', ‖newformCuspCoeff S Y n'‖ ^ 2
  let cf : (b e : ℕ) → DirichletCharacter ℂ (S.p ^ (S.a - b)) → ℂ := fun b e χ =>
    alEig S / (Nat.totient (S.p ^ (S.a - b)) : ℂ) * twistGaussSum S χ * E (S.a - b) χ e
  let F0 : ℕ → ℕ → ℝ := fun b e =>
    if b = S.a then (cardB S : ℝ) * (if e = S.a then 1 else 0)
    else if b = 0 then (cardB S : ℝ) * ((S.p ^ S.a : ℕ) : ℝ) * (if e = 0 then ‖κ‖ ^ 2 else 0)
    else (cardB S : ℝ) * ((Nat.totient (S.p ^ (S.a - b)) : ℕ) : ℝ) *
      ∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)), ‖cf b e χ‖ ^ 2
  have hfac : ∀ e n' : ℕ, ¬ S.p ∣ n' → n' ≠ 0 → S.p ^ e * n' ≠ 0 ∧
      (S.p ^ e * n').factorization S.p = e ∧
      (S.p ^ e * n') / S.p ^ (S.p ^ e * n').factorization S.p = n' := by
    intro e n' hn' hn0
    obtain ⟨h1, h2⟩ := Local.factorization_pow_mul (b := e) hp hn' hn0
    exact ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn0, h1, h2⟩
  have key : ∀ b c' e n' : ℕ, b ≤ S.a → c' ∣ S.M → ¬ S.p ∣ n' → n' ≠ 0 →
      ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) =>
        Nat.gcd (x 1 0).val g.q = S.p ^ b * c'), ‖Hecke.slashCoeffMod g x (S.p ^ e * n')‖ ^ 2 =
      F0 b e * Ψ c' n' := by
    intro b c' e n' hba hc' hn' hn0
    rw [sum_slashCoeffMod_split S hba hc']
    set f : SL(2, ZMod (S.p ^ S.a)) → ℝ := fun xp =>
      ∑ Y ∈ mCell S c', ‖Hecke.slashCoeff g (liftP S xp * liftM S Y) (S.p ^ e * n')‖ ^ 2 with hf_def
    have hf : ∀ γ x : SL(2, ZMod (S.p ^ S.a)), γ 1 0 = 0 → f (γ * x) = f x := by
      intro γ x hγ
      simp only [hf_def]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [slashCoeff_liftP_mul_left S x γ hγ Y]
    change ∑ xp ∈ pCell S b, f xp = _
    by_cases hbt : b = S.a
    · -- the top cell `b = a`
      subst hbt
      rw [sum_pCell_pos S f hf (by have := S.ha; omega) le_rfl]
      have h1 : ∀ u : (ZMod (S.p ^ (S.a - S.a)))ˣ,
          f (lowerUnip ((S.p ^ S.a * (u : ZMod (S.p ^ (S.a - S.a))).val : ℕ) :
            ZMod (S.p ^ S.a))) = f 1 := by
        intro u
        have h0 : ((S.p ^ S.a * (u : ZMod (S.p ^ (S.a - S.a))).val : ℕ) : ZMod (S.p ^ S.a)) = 0 :=
          (CharP.cast_eq_zero_iff (ZMod (S.p ^ S.a)) (S.p ^ S.a) _).mpr (dvd_mul_right _ _)
        rw [h0, lowerUnip_zero]
      rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ,
        ZMod.card_units_eq_totient, Nat.sub_self, pow_zero, Nat.totient_one, one_smul]
      simp only [hf_def]
      rw [Finset.sum_congr rfl fun Y _ => by rw [slashCoeff_cell_top S Y e hn']]
      simp only [F0, ite_true]
      split_ifs <;> simp [Ψ]
    by_cases hb0 : b = 0
    · -- the bottom cell `b = 0`
      subst hb0
      rw [sum_pCell_zero S f hf]
      have h1 : ∀ d : ZMod (S.p ^ S.a), f (sMat _ * upperUnip d) = f (sMat _) := by
        intro d
        simp only [hf_def]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [norm_slashCoeff_liftP_mul_upperUnip]
      rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      simp only [hf_def]
      rw [Finset.sum_congr rfl fun Y _ => by rw [hκ Y e n' hn']]
      have hne : (0 : ℕ) ≠ S.a := by have := S.ha; omega
      simp only [F0, ite_eq_right hne, ite_true]
      split_ifs with he
      · simp only [norm_mul, mul_pow, ← Finset.mul_sum]
        rw [sum_mCell_conjD S w0 c' (fun Y => ‖newformCuspCoeff S Y n'‖ ^ 2)]
        push_cast
        ring
      · simp
    -- the middle cells `1 ≤ b < a`
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    have hblt : b < S.a := lt_of_le_of_ne hba hbt
    have hj : S.a - b < S.a := by omega
    rw [sum_pCell_pos S f hf hb1 hba]
    have hcell : ∀ u : (ZMod (S.p ^ (S.a - b)))ˣ,
        f (lowerUnip ((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ) : ZMod (S.p ^ S.a))) =
          ‖∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
            χ (-(u : ZMod (S.p ^ (S.a - b)))) * (cf b e χ * ω (S.a - b) χ n')‖ ^ 2 *
              Ψ c' n' := by
      intro u
      have hu : ¬ S.p ∣ (u : ZMod (S.p ^ (S.a - b))).val := by
        intro h
        have hcop := ZMod.val_coe_unit_coprime u
        have h2 : S.p ∣ Nat.gcd (u : ZMod (S.p ^ (S.a - b))).val (S.p ^ (S.a - b)) :=
          Nat.dvd_gcd h (dvd_pow_self _ (by omega))
        rw [hcop.gcd_eq_one] at h2
        exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
      have hpt : ∀ Y : SL(2, ZMod S.M),
          Hecke.slashCoeff g (liftP S (lowerUnip ((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ) :
            ZMod (S.p ^ S.a))) * liftM S Y) (S.p ^ e * n') =
          (∑ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
            χ (-(u : ZMod (S.p ^ (S.a - b)))) * (cf b e χ * ω (S.a - b) χ n')) *
            newformCuspCoeff S
                (Hecke.conjD (w e) (upperUnip ((S.p ^ b * (u : ZMod (S.p ^ (S.a - b))).val : ℕ) :
              ZMod S.M) * Y)) n' := by
        intro Y
        obtain ⟨σ, hσ, hcc⟩ := slashCoeff_cell S hblt hu Y
        rw [hcc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [((hEω _ χ hj).2 _ σ hσ).qCoeff_eq (Hecke.q_pos g)]
        obtain ⟨hne, h1, h2⟩ := hfac e n' hn' hn0
        simp only [ite_eq_right hne]
        rw [h2, h1, ZMod.natCast_zmod_val]
        simp only [cf]
        ring
      simp only [hf_def]
      rw [Finset.sum_congr rfl fun Y _ => by rw [hpt Y]]
      simp only [norm_mul, mul_pow, ← Finset.mul_sum]
      congr 1
      rw [sum_mCell_upperUnip S _ c' (fun Y => ‖newformCuspCoeff S (Hecke.conjD (w e) Y) n'‖ ^ 2),
        sum_mCell_conjD S (w e) c' (fun Y => ‖newformCuspCoeff S Y n'‖ ^ 2)]
    rw [Finset.sum_congr rfl fun u _ => hcell u, ← Finset.sum_mul]
    have hpl := plancherel (N := S.p ^ (S.a - b)) (fun χ => cf b e χ * ω (S.a - b) χ n')
    rw [hpl]
    have hω : ∀ χ : DirichletCharacter ℂ (S.p ^ (S.a - b)),
        ‖cf b e χ * ω (S.a - b) χ n'‖ ^ 2 = ‖cf b e χ‖ ^ 2 := by
      intro χ
      rw [norm_mul, (hEω _ χ hj).1 n' hn', mul_one]
    simp only [hω]
    simp only [F0, ite_eq_right hbt, ite_eq_right hb0]
    ring
  refine ⟨fun b e => F0 b e / K, Ψ, fun c hc n hn => ?_⟩
  unfold level at hc
  have hc0 : c ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hc))
  have hcb := (Nat.ordProj_mul_ordCompl_eq_self c S.p).symm
  have hne := (Nat.ordProj_mul_ordCompl_eq_self n S.p).symm
  have hqa : g.q.factorization S.p = S.a := by
    rw [S.hqM, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (NeZero.ne S.M),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd S.hpM, add_zero]
  have hb : c.factorization S.p ≤ S.a := by
    have := ((Nat.factorization_le_iff_dvd hc0 hq0).mpr hc) S.p
    rwa [hqa] at this
  have hc' : c / S.p ^ c.factorization S.p ∣ S.M := by
    have h1 : c / S.p ^ c.factorization S.p ∣ S.p ^ S.a * S.M := by
      rw [← S.hqM]; exact (Nat.ordCompl_dvd c S.p).trans hc
    exact ((Nat.coprime_ordCompl hp hc0).pow_left S.a).symm.dvd_of_dvd_mul_left h1
  have hn' : ¬ S.p ∣ n / S.p ^ n.factorization S.p := Nat.not_dvd_ordCompl hp hn
  have hn0' : n / S.p ^ n.factorization S.p ≠ 0 := (Nat.ordCompl_pos S.p hn).ne'
  have hbeta : Hecke.beta g c n = ((K⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) =>
      Nat.gcd (x 1 0).val g.q = c), ‖Hecke.slashCoeffMod g x n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Local.Exact.sum_slashCoeffMod_eq g c n, ← mul_assoc, inv_mul_cancel₀ hK, one_mul,
        Hecke.beta]
    push_cast
    rfl
  rw [hbeta]
  congr 1
  have h := key (c.factorization S.p) (c / S.p ^ c.factorization S.p) (n.factorization S.p)
    (n / S.p ^ n.factorization S.p) hb hc' hn' hn0'
  rw [← hcb, ← hne] at h
  rw [h]
  field_simp

/-- Separation at the prime of a `Setup`. -/
theorem primeSeparates_of_setup : Local.PrimeSeparates g S.p :=
  Local.primeSeparates_of_beta_formula g S.hp (exists_beta_formula S)

/-- **Separation at a squareful prime.** -/
theorem primeSeparates_of_sq_dvd (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpq : p ^ 2 ∣ level g) : Local.PrimeSeparates g p := by
  have hq0 : g.q ≠ 0 := NeZero.ne g.q
  set a := g.q.factorization p with ha_def
  have ha : 2 ≤ a := (hp.pow_dvd_iff_le_factorization hq0).mp hpq
  let S : Setup g :=
    { p := p, a := a, M := g.q / p ^ a, hp := hp, ha := ha
      hqM := (Nat.ordProj_mul_ordCompl_eq_self g.q p).symm
      hpM := Nat.not_dvd_ordCompl hp hq0 }
  exact primeSeparates_of_setup S

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
