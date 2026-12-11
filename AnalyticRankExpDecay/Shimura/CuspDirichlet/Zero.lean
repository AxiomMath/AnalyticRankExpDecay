module

public import Mathlib.NumberTheory.SmoothNumbers

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Split
public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.CuspDirichlet.EulerH
import AnalyticRankExpDecay.Shimura.CuspDirichlet.HLocal
import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalValues

/-!
# The constant term: `ζ^{(N)}(2w) ∑_{N ∣ c} β_0(c) c^{-w} = φ(N₁) N₁^{-2w} ζ(2w - 1)`

`β_0(d²) = φ(d)` and `β_0(c) = 0` for `c` not a square. With `N₁ = ∏_{p ∣ N} p^{⌈v_p(N)/2⌉}`
(`halfN`), `N ∣ d² ↔ N₁ ∣ d`, and `φ(N₁ d') = φ(N₁) d'` for `N`-smooth `d'`, so the `N`-part is
`φ(N₁) N₁^{-2w} ∏_{p ∣ N} (1 - p^{1-2w})⁻¹`; the prime-to-`N` part is
`ζ^{(N)}(2w)⁻¹ ζ(2w - 1) ∏_{p ∣ N} (1 - p^{1-2w})`. The Euler factors at `p ∣ N` cancel.

## Main results

* `beta_zero_sq`, `beta_zero_of_not_isSquare`: the values of `β_0`.
* `dvd_sq_iff_halfN_dvd`: `N ∣ d² ↔ N₁ ∣ d`.
* `hasSum_term_betaSmoothPart_zero`: the `N`-part for `m = 0`.
* `LSeries_betaCoprimePart_zero`: the prime-to-`N` part for `m = 0`.
* `zetaDelSq_mul_LSeries_betaDvd_zero`: the identity of the title.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped LSeries.notation

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-! ### `β_0` -/

theorem beta_zero_prime_pow_two_mul {p : ℕ} (hp : p.Prime) (j : ℕ) :
    beta 0 (p ^ (2 * j)) = (Nat.totient (p ^ j) : ℤ) := by
  rcases j with _ | j
  · simp [beta_one]
  have h := beta_zero_prime_pow_succ hp (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, show (2 * (j + 1)) / 2 = j + 1 by omega,
    show (2 * j + 1) / 2 = j by omega] at h
  rw [Nat.totient_prime_pow hp (by omega)]
  have h' : ((beta 0 (p ^ (2 * (j + 1))) : ℤ) : ℂ) =
      (((p ^ (j + 1 - 1) * (p - 1) : ℕ) : ℤ) : ℂ) := by
    rw [h, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub hp.one_le]
    ring
  exact_mod_cast h'

theorem beta_zero_prime_pow_odd {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : Odd v) :
    beta 0 (p ^ v) = 0 := by
  obtain ⟨j, rfl⟩ := hv
  have h := beta_zero_prime_pow_succ hp (2 * j)
  rw [show 2 * j + 1 = 2 * j + 1 by rfl, show (2 * j + 1) / 2 = j by omega,
    show (2 * j) / 2 = j by omega, sub_self] at h
  exact_mod_cast h

theorem beta_zero_sq (d : ℕ) : beta 0 (d ^ 2) = (Nat.totient d : ℤ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp _ => rw [← pow_mul, mul_comm, beta_zero_prime_pow_two_mul hp]
  | zero => simp
  | one => simp [beta_one]
  | coprime a b _ _ hab ha hb =>
    rw [mul_pow, (beta_isMultiplicative 0).map_mul_of_coprime (Nat.Coprime.pow 2 2 hab), ha, hb,
      Nat.totient_mul hab]
    push_cast; ring

theorem beta_zero_of_not_isSquare {c : ℕ} (hc : ¬ IsSquare c) : beta 0 c = 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [Nat.isSquare_iff_even_factorization] at hc
  push Not at hc
  obtain ⟨p, hp, hodd⟩ := hc
  rw [← Nat.ordProj_mul_ordCompl_eq_self c p,
    (beta_isMultiplicative 0).map_mul_of_coprime
      (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hc0)),
    beta_zero_prime_pow_odd hp hodd, zero_mul]

/-! ### `N₁` -/

/-- `N₁ = ∏_{p ∣ N} p^{⌈v_p(N)/2⌉}`. -/
def halfN (N : ℕ) : ℕ :=
  (Finsupp.mapRange (fun v => (v + 1) / 2) (by norm_num) N.factorization).prod (· ^ ·)

theorem factorization_halfN (N : ℕ) :
    (halfN N).factorization =
      Finsupp.mapRange (fun v => (v + 1) / 2) (by norm_num) N.factorization := by
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  exact Nat.prime_of_mem_primeFactors
    (Nat.support_factorization N ▸ Finsupp.support_mapRange hp)

theorem halfN_ne_zero (N : ℕ) : halfN N ≠ 0 := by
  rw [halfN, Finsupp.prod]
  refine Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ ?_)
  exact (Nat.prime_of_mem_primeFactors
    (Nat.support_factorization N ▸ Finsupp.support_mapRange hp)).ne_zero

theorem dvd_sq_iff_halfN_dvd {N d : ℕ} (hN0 : N ≠ 0) (hd : d ≠ 0) : N ∣ d ^ 2 ↔ halfN N ∣ d := by
  rw [← Nat.factorization_le_iff_dvd hN0 (pow_ne_zero 2 hd),
    ← Nat.factorization_le_iff_dvd (halfN_ne_zero N) hd, factorization_halfN, Nat.factorization_pow]
  constructor
  · intro h p
    have := h p
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at this ⊢
    omega
  · intro h p
    have := h p
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at this ⊢
    omega

theorem primeFactors_halfN (N : ℕ) : (halfN N).primeFactors = N.primeFactors := by
  rw [← Nat.support_factorization, ← Nat.support_factorization, factorization_halfN]
  ext p
  simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
  omega

theorem totient_mul_of_primeFactors_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.primeFactors ⊆ a.primeFactors) : Nat.totient (a * b) = b * Nat.totient a := by
  have hpf : (a * b).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha hb, Finset.union_eq_left.mpr h]
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.totient_eq_div_primeFactors_mul a, hpf,
    mul_comm a b, Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd a), mul_assoc]

theorem isSmooth_iff_mem_factoredNumbers {N a : ℕ} (hN0 : N ≠ 0) :
    IsSmooth N a ↔ a ∈ Nat.factoredNumbers N.primeFactors := by
  rw [Nat.mem_factoredNumbers', IsSmooth]
  simp only [Nat.mem_primeFactors]
  exact ⟨fun h p hp hpa => ⟨hp, h p hp hpa, hN0⟩, fun h p hp hpa => (h p hp hpa).2.1⟩

/-! ### The `N`-part -/

/-- `n ↦ n^{-u}` as a monoid homomorphism. -/
def cpowHom (u : ℂ) : ℕ →* ℂ where
  toFun n := (n : ℂ) ^ (-u)
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, natCast_mul_natCast_cpow]

theorem cast_sq_cpow (x : ℕ) (w : ℂ) : (((x ^ 2 : ℕ) : ℂ)) ^ w = (x : ℂ) ^ (2 * w) := by
  rw [natCast_pow_cpow, ← cpow_nat_mul]; norm_num

theorem hasSum_term_betaSmoothPart_zero {N : ℕ} (hN0 : N ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    HasSum (LSeries.term (betaSmoothPart N 0) w)
      (Nat.totient (halfN N) * (halfN N : ℂ) ^ (-(2 * w)) *
        ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * w - 1)))⁻¹) := by
  have hu : 2 * w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set f := cpowHom (2 * w - 1)
  have hgeo :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f := f)
      (fun {p} hp => by
        change ‖(p : ℂ) ^ (-(2 * w - 1))‖ < 1
        exact norm_natCast_cpow_neg_lt_one hp (by simp; linarith)) N.primeFactors).2
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)] at hgeo
  set N₁ := halfN N
  have hN₁ := halfN_ne_zero N
  set C : ℂ := Nat.totient N₁ * (N₁ : ℂ) ^ (-(2 * w))
  have hC := hgeo.mul_left C
  set g : Nat.factoredNumbers N.primeFactors → ℕ := fun d => (N₁ * d) ^ 2
  have hg : Function.Injective g := by
    intro a b hab
    have : N₁ * (a : ℕ) = N₁ * b := Nat.pow_left_injective two_ne_zero hab
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN₁) this)
  rw [← hg.hasSum_iff]
  · convert hC using 1
    swap; · rfl
    funext d
    obtain ⟨d, hd⟩ := d
    have hd0 : d ≠ 0 := hd.1
    have hsm : IsSmooth N d := (isSmooth_iff_mem_factoredNumbers hN0).mpr hd
    simp only [Function.comp_apply, g, f, cpowHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ (mul_ne_zero hN₁ hd0)), betaSmoothPart, ite_eq_left,
      beta_zero_sq,
      totient_mul_of_primeFactors_subset hN₁ hd0, cast_sq_cpow]
    · rw [Nat.cast_mul (halfN N), natCast_mul_natCast_cpow, div_eq_mul_inv,
        cpow_neg, cpow_sub _ _ (show ((d : ℕ) : ℂ) ≠ 0 by exact_mod_cast hd0), cpow_one]
      simp only [C, N₁, cpow_neg]
      have h1 : ((halfN N : ℕ) : ℂ) ^ (2 * w) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hN₁))
      have h2 : ((d : ℕ) : ℂ) ^ (2 * w) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hd0))
      have h3 : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0
      push_cast
      field_simp
    · intro p hp
      rw [primeFactors_halfN]
      have hp' := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp'.1, hsm p hp'.1 hp'.2.1, hN0⟩
    · refine ⟨fun p hp hpd => ?_, ?_⟩
      · refine (hp.dvd_mul.mp (hp.dvd_of_dvd_pow hpd)).elim (fun h => ?_) (hsm p hp)
        have : p ∈ (halfN N).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hN₁⟩
        rw [primeFactors_halfN] at this
        exact (Nat.mem_primeFactors.mp this).2.1
      · exact (dvd_sq_iff_halfN_dvd hN0 (mul_ne_zero hN₁ hd0)).mpr (dvd_mul_right _ _)
  · intro x hx
    by_contra hne
    apply hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hne (LSeries.term_zero _ _)
    rw [LSeries.term_of_ne_zero hx0] at hne
    have hgx : betaSmoothPart N 0 x ≠ 0 := fun h => hne (by rw [h, zero_div])
    rw [betaSmoothPart] at hgx
    split_ifs at hgx with hcond
    swap; · exact absurd rfl hgx
    have hb : beta 0 x ≠ 0 := by exact_mod_cast hgx
    have hsq : IsSquare x := by by_contra h; exact hb (beta_zero_of_not_isSquare h)
    obtain ⟨d, rfl⟩ := hsq
    have hd0 : d ≠ 0 := by rintro rfl; simp at hx0
    have hdsq : d * d = d ^ 2 := by ring
    obtain ⟨d', rfl⟩ := (dvd_sq_iff_halfN_dvd hN0 hd0).mp (hdsq ▸ hcond.2)
    refine ⟨⟨d', ?_⟩, by simp [g]; ring⟩
    rw [← isSmooth_iff_mem_factoredNumbers hN0]
    intro p hp hpd
    exact hcond.1 p hp (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpd _) _)

/-! ### The prime-to-`N` part -/

theorem summable_norm_term_of_le_beta {f : ℕ → ℂ} (m : ℤ) (hf : ∀ c, ‖f c‖ ≤ ‖(beta m c : ℂ)‖)
    {w : ℂ} (hw : 3 < w.re) : Summable (fun n => ‖LSeries.term f w n‖) :=
  summable_norm_iff.mpr (lseriesSummable_of_le_beta m hf hw)

theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := norm_natCast_cpow_neg_lt_one hp hs
  rw [show (p : ℂ) ^ (-s) = 1 by linear_combination -h, norm_one] at this
  exact lt_irrefl _ this

theorem LSeries_betaCoprimePart_zero {N : ℕ} (hN0 : N ≠ 0) {w : ℂ} (hw : 3 < w.re) :
    LSeries (betaCoprimePart N 0) w = (zetaDelSq N w)⁻¹ * riemannZeta (2 * w - 1) *
      ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * w - 1))) := by
  have hs' : 1 < (2 * w - 1).re := by simp; linarith
  have h := LSeries_eq_of_local hN0 (betaCoprimePart_one N 0) (betaCoprimePart_mul N 0)
    (summable_norm_term_of_le_beta 0 (norm_betaCoprimePart_le N 0) hw) (1 : DirichletCharacter ℂ 1)
        hs'
    (by simp; linarith) (fun _ => 1) ∅ (by simp) (fun _ _ => rfl)
    (fun p hp => tsum_term_betaCoprimePart_of_dvd 0 w p.2 hp) (fun p hp => ?_)
  · rw [h, DirichletCharacter.LSeries_modOne_eq, LSeries_one_eq_riemannZeta hs']
    simp only [DirichletCharacter.modOne_eq_one', one_mul, Finset.prod_empty, mul_one]
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have hpX : (p : ℂ) * ((p : ℂ) ^ (-w)) ^ 2 = (p : ℂ) ^ (-(2 * w - 1)) := by
      rw [← cpow_nat_mul, show -(2 * w - 1) = 1 + ((2 : ℕ) : ℂ) * -w by push_cast; ring,
        cpow_add _ _ hp0, cpow_one]
    have hX2 : ((p : ℂ) ^ (-w)) ^ 2 = (p : ℂ) ^ (-(2 * w)) := by
      rw [← cpow_nat_mul]; push_cast; ring_nf
    have hX : ‖(p : ℂ) * ((p : ℂ) ^ (-w)) ^ 2‖ < 1 := by
      rw [hpX]; exact norm_natCast_cpow_neg_lt_one p.2 (by simp; linarith)
    rw [funext (term_betaCoprimePart_of_not_dvd 0 w p.2 hp),
        (hasSum_beta_zero_prime_pow p.2 hX).tsum_eq,
      DirichletCharacter.modOne_eq_one', one_mul, mul_one, hpX, hX2]

theorem zetaDelSq_ne_zero (N : ℕ) {w : ℂ} (hw : 1 / 2 < w.re) : zetaDelSq N w ≠ 0 := by
  rw [zetaDelSq]
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)) ?_
  exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
    one_sub_prime_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp) (by simp; linarith))

/-- The constant term. -/
theorem zetaDelSq_mul_LSeries_betaDvd_zero {N : ℕ} (hN0 : N ≠ 0) {w : ℂ} (hw : 3 < w.re) :
    zetaDelSq N w * LSeries (betaDvd N 0) w =
      riemannZeta (2 * w - 1) * (Nat.totient (halfN N) * (halfN N : ℂ) ^ (-(2 * w))) := by
  rw [LSeries_betaDvd hN0 0 hw, LSeries_betaCoprimePart_zero hN0 hw, LSeries,
    (hasSum_term_betaSmoothPart_zero hN0 (by linarith)).tsum_eq]
  have h1 := zetaDelSq_ne_zero N (w := w) (by linarith)
  have h2 : ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * w - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp =>
      one_sub_prime_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp) (by simp; linarith))
  rw [Finset.prod_inv_distrib]
  field_simp


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
