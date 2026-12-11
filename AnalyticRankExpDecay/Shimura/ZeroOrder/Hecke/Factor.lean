module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Split
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Beta

import Mathlib.NumberTheory.LSeries.Linearity

import AnalyticRankExpDecay.ModularForms.RankinSelberg.LatticeThetaTransform

/-!
# The cusp series as a product of a coprime part and a `q`-smooth part

Write every `n ≠ 0` as `n = n' m` with `n'` prime to `q` and `m` `q`-smooth. By the
multiplicativity of `β` away from `q`, `β(c₀, n' m) = |a(n')|² β(c₀, m)`, so

`𝓛(c₀; s) = L^{(q)}(s) · 𝓟(c₀; s)`,  `L^{(q)}(s) = ∑_{(n, q) = 1} |a(n)|² n^{-s}`,
`𝓟(c₀; s) = ∑_{m q-smooth} β(c₀, m) m^{-s}`,

for `Re s > k`. Hence the rank one of the cusp series reduces to the rank one of their
`q`-smooth parts.

## Main definitions

* `coprimeRS`, `smoothRS`: the series `L^{(q)}(s)` and `𝓟(c₀; s)`.
* `CuspSmoothRankOne`: rank one of `c₀ ↦ 𝓟(c₀; s)`.

## Main results

* `cuspRS_eq_mul`: `𝓛(c₀; s) = L^{(q)}(s) 𝓟(c₀; s)` for `Re s > k`.
* `cuspRSRankOne_of_smooth`: `CuspSmoothRankOne g → CuspRSRankOne g`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.RankinSelberg AnalyticRankExpDecay.Shimura.CuspDirichlet
open scoped LSeries.notation

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

open Classical in
/-- `[(n, q) = 1] |a(n)|²`. -/
def coprimePart (g : HolomorphicNewform) (n : ℕ) : ℂ :=
  if Nat.Coprime n g.q then ((‖aCoef g n‖ ^ 2 : ℝ) : ℂ) else 0

open Classical in
/-- `[n ≠ 0 q-smooth] β(c₀, n)`. -/
def smoothPart (g : HolomorphicNewform) (c₀ n : ℕ) : ℂ :=
  if n ≠ 0 ∧ IsSmooth g.q n then beta g c₀ n else 0

/-- `L^{(q)}(s) = ∑_{(n,q)=1} |a(n)|² n^{-s}`. -/
def coprimeRS (g : HolomorphicNewform) (s : ℂ) : ℂ := LSeries (coprimePart g) s

/-- `𝓟(c₀; s) = ∑_{n q-smooth} β(c₀, n) n^{-s}`. -/
def smoothRS (g : HolomorphicNewform) (c₀ : ℕ) (s : ℂ) : ℂ := LSeries (smoothPart g c₀) s

/-- `β(c₀, ·)` is the Dirichlet convolution of the coprime and the `q`-smooth parts. -/
theorem beta_eq_convolution (g : HolomorphicNewform) (c₀ : ℕ) {n : ℕ} (hn : n ≠ 0) :
    beta g c₀ n = (coprimePart g ⍟ smoothPart g c₀) n := by
  have hN0 : g.q ≠ 0 := NeZero.ne g.q
  rw [LSeries.convolution_def]
  dsimp only
  set a0 := Nat.gcd n (g.q ^ n)
  set b0 := n / a0
  have ha0 : a0 ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne'
  have hac : a0 ∣ n := Nat.gcd_dvd_left n _
  have hab0 : a0 * b0 = n := Nat.mul_div_cancel' hac
  have hb0 : b0 ≠ 0 := by
    intro h; rw [h, mul_zero] at hab0; exact hn hab0.symm
  have hs0 : IsSmooth g.q a0 := smooth_gcd_pow
  have hcop0 : Nat.Coprime b0 g.q := coprime_div_gcd_pow hN0 hn
  have hcopab : Nat.Coprime b0 a0 := by
    apply Nat.coprime_of_dvd'
    intro k hk hkb hka
    have := Nat.dvd_gcd hkb (hs0 k hk hka)
    rwa [hcop0.gcd_eq_one] at this
  have hmem : (b0, a0) ∈ n.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]; exact ⟨by rw [mul_comm]; exact hab0, hn⟩
  rw [Finset.sum_eq_single (b0, a0)]
  · simp only [coprimePart, smoothPart, ite_eq_left hcop0,
      ite_eq_left (show a0 ≠ 0 ∧ IsSmooth g.q a0 from ⟨ha0, hs0⟩)]
    rw [← hab0, mul_comm, beta_coprime_mul g c₀ b0 hcop0 a0 hcopab]
  · intro x hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    by_cases hc : Nat.Coprime x.1 g.q
    · by_cases hs : x.2 ≠ 0 ∧ IsSmooth g.q x.2
      · exfalso
        apply hne
        have hx1 : x.1 ≠ 0 := by intro h; rw [h, zero_mul] at hx; exact hn hx.1.symm
        have h2 : x.2 = a0 := by
          rw [← gcd_pow_eq_of_smooth hN0 hs.1 hx1 hs.2 hc, mul_comm, hx.1]
        have h1 : x.1 = b0 := by
          rw [show b0 = n / a0 from rfl, ← hx.1, ← h2, Nat.mul_div_cancel _
            (Nat.pos_of_ne_zero hs.1)]
        ext
        · exact h1
        · exact h2
      · simp [smoothPart, hs]
    · simp [coprimePart, hc]
  · intro h; exact absurd hmem h

theorem lseriesSummable_smoothPart (g : HolomorphicNewform) (c₀ : ℕ) {s : ℂ}
    (hs : (g.k : ℝ) < s.re) : LSeriesSummable (smoothPart g c₀) s := by
  have hsum : ∀ r ∈ cuspSet g c₀,
      LSeriesSummable (fun n : ℕ => ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)) s :=
    fun r _ => LSeriesSummable_norm_sq_gamma_cusp (gammaSlashCusp (rsForm g) (cuspRepSL2 r)) hs
  have hβ : (fun n => beta g c₀ n) =
      ∑ r ∈ cuspSet g c₀, (fun n : ℕ => ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)) := by
    funext n; simp [beta, Finset.sum_apply]
  have hβs : LSeriesSummable (fun n => beta g c₀ n) s := by
    rw [hβ]; exact LSeriesSummable.sum hsum
  refine Summable.of_norm_bounded hβs.norm (fun n => LSeries.norm_term_le s ?_)
  unfold smoothPart
  split_ifs
  · rfl
  · simp

/-- **`𝓛(c₀; s) = L^{(q)}(s) 𝓟(c₀; s)`** for `Re s > k`. -/
theorem cuspRS_eq_mul (g : HolomorphicNewform) (c₀ : ℕ) {s : ℂ} (hs : (g.k : ℝ) < s.re) :
    cuspRS g c₀ s = coprimeRS g s * smoothRS g c₀ s := by
  have hsum : ∀ r ∈ cuspSet g c₀,
      LSeriesSummable (fun n : ℕ => ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)) s :=
    fun r _ => LSeriesSummable_norm_sq_gamma_cusp (gammaSlashCusp (rsForm g) (cuspRepSL2 r)) hs
  have hβ : (fun n => beta g c₀ n) =
      ∑ r ∈ cuspSet g c₀, (fun n : ℕ => ((‖slashCoeff g (cuspRepSL2 r) n‖ ^ 2 : ℝ) : ℂ)) := by
    funext n; simp [beta, Finset.sum_apply]
  have hβs : LSeriesSummable (fun n => beta g c₀ n) s := by
    rw [hβ]; exact LSeriesSummable.sum hsum
  have hdom : ∀ {F G : ℕ → ℂ}, LSeriesSummable F s → (∀ n, ‖G n‖ ≤ ‖F n‖) →
      LSeriesSummable G s := fun hF hle =>
    Summable.of_norm_bounded hF.norm (fun n => LSeries.norm_term_le s (hle n))
  have hF : LSeriesSummable (coprimePart g) s := by
    refine hdom (ThetaRankinSelberg.LSeriesSummable_norm_sq_qExpansion_coeff (rsForm g) hs)
      (fun n => ?_)
    unfold coprimePart
    split_ifs
    · rfl
    · simp
  have hG : LSeriesSummable (smoothPart g c₀) s := by
    refine hdom hβs (fun n => ?_)
    unfold smoothPart
    split_ifs
    · rfl
    · simp
  rw [cuspRS_eq, ← LSeries_sum hsum, ← hβ,
    LSeries_congr (fun {n} hn => beta_eq_convolution g c₀ hn) s, LSeries_convolution' hF hG]
  rfl

/-- Rank one (log-modularity in `c₀`) of the `q`-smooth parts `𝓟(c₀; s)`. -/
def CuspSmoothRankOne (g : HolomorphicNewform) : Prop :=
  ∀ c₀ c₁ : ℕ, c₀ ∣ level g → c₁ ∣ level g → ∀ s : ℂ, (g.k : ℝ) < s.re →
    smoothRS g c₀ s * smoothRS g c₁ s =
      smoothRS g (Nat.gcd c₀ c₁) s * smoothRS g (Nat.lcm c₀ c₁) s

/-- Rank one of the `q`-smooth parts gives rank one of the cusp series. -/
theorem cuspRSRankOne_of_smooth (g : HolomorphicNewform) (h : CuspSmoothRankOne g) :
    CuspRSRankOne g := by
  intro c₀ c₁ h₀ h₁ s hs
  rw [cuspRS_eq_mul g c₀ hs, cuspRS_eq_mul g c₁ hs, cuspRS_eq_mul g _ hs, cuspRS_eq_mul g _ hs]
  linear_combination coprimeRS g s ^ 2 * h c₀ c₁ h₀ h₁ s hs

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
