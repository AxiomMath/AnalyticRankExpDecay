module

public import AnalyticRankExpDecay.Twists.AtkinLi.NewformCoefficients
import Mathlib.Tactic.TypeStar

/-!
# The coefficient algebra of the Atkin–Li argument

Let `a` be the coefficient sequence of a newform `h` (multiplicative at `p`, with its local
behaviour at `p` governed by `b = v_p(q_h)`), and let `s = ∑ c_i V_{p^{j_i} d_i} a` (`p ∤ d_i`,
`j_i ≤ m`) with `s(1) = 1` and `s(pn) = 0`. If moreover
`C s = ∑ c_i μ_{j_i} V_{p^{m-j_i} d_i} a` with `μ_j = κ p^{-j} p^{(m-j)(k-1)}`, `κ ≠ 0`, `m ≥ 1`,
and `m ≥ 2` when `b = 0`, we reach a contradiction. This is the combinatorial heart of the
Atkin–Li bound on the level of a ramified twist (`Twists/AtkinLi/Core.lean`).

Grouping by the `p`-part, `s = ∑_t V_{p^t} A_t` with each `A_t` of `p`-type
(`A(p^i n) = a(p^i) A(n)` for `p ∤ n`), and such decompositions are unique. The relation
`U_p s = 0` and the `W`-relation then determine the `A_t` in terms of `A_0` (with `A_0(1) = 1`),
and the two relations are incompatible.

## Main results

* `IsPType`: sequences of `p`-type for `a`, closed under sums and scalars.
* `seqV_component_unique`: uniqueness of the `p`-graded decomposition `∑_t V_{p^t} A_t`.
* `false_of_seqV_relations`: the contradiction described above.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Finset

theorem seqV_one (A : ℕ → ℂ) (n : ℕ) : seqV 1 A n = A n := by simp [seqV]

theorem seqV_mul {e f : ℕ} (A : ℕ → ℂ) (n : ℕ) :
    seqV (e * f) A n = seqV e (seqV f A) n := by
  unfold seqV
  by_cases hen : e ∣ n
  · rw [ite_eq_left hen]
    by_cases hf : f ∣ n / e
    · rw [ite_eq_left hf, ite_eq_left ((Nat.dvd_div_iff_mul_dvd hen).mp hf), Nat.div_div_eq_div_mul]
    · rw [ite_eq_right hf, ite_eq_right (fun h => hf ((Nat.dvd_div_iff_mul_dvd hen).mpr h))]
  · rw [ite_eq_right hen, ite_eq_right (fun h => hen (dvd_of_mul_right_dvd h))]

theorem seqV_add (e : ℕ) (A B : ℕ → ℂ) (n : ℕ) :
    seqV e (fun m => A m + B m) n = seqV e A n + seqV e B n := by
  unfold seqV; split_ifs <;> simp

theorem seqV_smul (e : ℕ) (c : ℂ) (A : ℕ → ℂ) (n : ℕ) :
    seqV e (fun m => c * A m) n = c * seqV e A n := by
  unfold seqV; split_ifs <;> simp

theorem seqV_sum {ι : Type*} (s : Finset ι) (e : ℕ) (A : ι → ℕ → ℂ) (n : ℕ) :
    seqV e (fun m => ∑ i ∈ s, A i m) n = ∑ i ∈ s, seqV e (A i) n := by
  unfold seqV; split_ifs <;> simp

theorem seqV_pow_succ_mul {p : ℕ} (hp : 0 < p) (t : ℕ) (B : ℕ → ℂ) (n : ℕ) :
    seqV (p ^ (t + 1)) B (p * n) = seqV (p ^ t) B n := by
  unfold seqV
  by_cases h : p ^ t ∣ n
  · rw [ite_eq_left (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p h), ite_eq_left h, pow_succ',
      Nat.mul_div_mul_left _ _ hp]
  · rw [ite_eq_right (fun h' => h (by
        rw [pow_succ'] at h'; exact (Nat.mul_dvd_mul_iff_left hp).mp h')),
      ite_eq_right h]

theorem seqV_pow_of_not_dvd {p t : ℕ} (ht : 1 ≤ t) (B : ℕ → ℂ) {n : ℕ} (hn : ¬ p ∣ n) :
    seqV (p ^ t) B n = 0 := by
  unfold seqV
  rw [ite_eq_right fun h => hn ((dvd_pow_self p (by omega)).trans h)]

/-- A sequence of "`p`-type" for `a`: `B(p^i n) = a(p^i) B(n)` for `p ∤ n`. -/
def IsPType (p : ℕ) (a B : ℕ → ℂ) : Prop :=
  ∀ i n, ¬ p ∣ n → B (p ^ i * n) = a (p ^ i) * B n

theorem IsPType.add {p : ℕ} {a B B' : ℕ → ℂ} (h : IsPType p a B) (h' : IsPType p a B') :
    IsPType p a (fun m => B m + B' m) := fun i n hn => by
  simp only; rw [h i n hn, h' i n hn]; ring

theorem IsPType.smul {p : ℕ} {a B : ℕ → ℂ} (c : ℂ) (h : IsPType p a B) :
    IsPType p a (fun m => c * B m) := fun i n hn => by
  simp only; rw [h i n hn]; ring

theorem IsPType.sum {p : ℕ} {a : ℕ → ℂ} {ι : Type*} (s : Finset ι) {B : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, IsPType p a (B i)) : IsPType p a (fun m => ∑ i ∈ s, B i m) :=
  fun i n hn => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => h x hx i n hn

theorem isPType_seqV {p : ℕ} (hp : p.Prime) {a : ℕ → ℂ}
    (hmul : ∀ i n, ¬ p ∣ n → a (p ^ i * n) = a (p ^ i) * a n) {d : ℕ} (hd : ¬ p ∣ d) :
    IsPType p a (seqV d a) := by
  intro i n hn
  have hcop : Nat.Coprime d (p ^ i) :=
    Nat.Coprime.pow_right i (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd))
  unfold seqV
  by_cases hdn : d ∣ n
  · rw [ite_eq_left (hdn.mul_left _), ite_eq_left hdn, Nat.mul_div_assoc _ hdn]
    exact hmul i _ fun h => hn (h.trans (Nat.div_dvd_of_dvd hdn))
  · rw [ite_eq_right fun h => hdn (hcop.dvd_of_dvd_mul_left h), ite_eq_right hdn, mul_zero]

/-- **Uniqueness of the `p`-graded decomposition.** -/
theorem seqV_component_unique {p : ℕ} (hp : p.Prime) {a : ℕ → ℂ} (M : ℕ) (B : ℕ → ℕ → ℂ)
    (hB : ∀ t, IsPType p a (B t))
    (h : ∀ n, n ≠ 0 → ∑ t ∈ range (M + 1), seqV (p ^ t) (B t) n = 0) :
    ∀ t ≤ M, ∀ n, n ≠ 0 → B t n = 0 := by
  induction M generalizing B with
  | zero =>
    intro t ht n hn
    obtain rfl : t = 0 := by omega
    obtain ⟨i, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hn'0 : n' ≠ 0 := fun h0 => hn' (h0 ▸ dvd_zero p)
    have := h n' hn'0
    simp only [zero_add, range_one, sum_singleton, pow_zero, seqV_one] at this
    rw [hB 0 i n' hn', this, mul_zero]
  | succ M ih =>
    -- the `t = 0` component vanishes
    have h0 : ∀ n, n ≠ 0 → B 0 n = 0 := by
      intro n hn
      obtain ⟨i, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
      have hn'0 : n' ≠ 0 := fun h0 => hn' (h0 ▸ dvd_zero p)
      have := h n' hn'0
      rw [sum_range_succ', Finset.sum_eq_zero fun t _ => seqV_pow_of_not_dvd (by omega) _ hn',
        zero_add, pow_zero, seqV_one] at this
      rw [hB 0 i n' hn', this, mul_zero]
    have hrest := ih (fun t => B (t + 1)) (fun t => hB (t + 1)) (by
      intro n hn
      have := h (p * n) (mul_ne_zero hp.ne_zero hn)
      rw [sum_range_succ', pow_zero, seqV_one, h0 _ (mul_ne_zero hp.ne_zero hn), add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun t _ => (seqV_pow_succ_mul hp.pos t _ n).symm)
    intro t ht n hn
    rcases t with _ | t
    · exact h0 n hn
    · exact hrest t (by omega) n hn

theorem false_of_seqV_relations (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) (b m : ℕ) (hm : 1 ≤ m)
    (hb0 : b = 0 → 2 ≤ m)
    (a : ℕ → ℂ)
    (hmul : ∀ i n, ¬ p ∣ n → a (p ^ i * n) = a (p ^ i) * a n)
    (hgood : b = 0 → ∀ n, a (p * n) = a p * a n - (p : ℂ) ^ (k - 1) * seqV p a n)
    (hbad : 1 ≤ b → ∀ n, a (p * n) = a p * a n)
    (hone : b = 1 → a p ^ 2 = (p : ℂ) ^ (k - 2))
    (htwo : 2 ≤ b → a p = 0)
    {r : ℕ} (j d : Fin r → ℕ) (hj : ∀ i, j i ≤ m) (hd : ∀ i, ¬ p ∣ d i)
    (c : Fin r → ℂ) (s : ℕ → ℂ)
    (hs : ∀ n, s n = ∑ i, c i * seqV (p ^ j i * d i) a n)
    (hs1 : s 1 = 1) (hsp : ∀ n, s (p * n) = 0)
    (C κ : ℂ) (hκ : κ ≠ 0)
    (hW : ∀ n, C * s n = ∑ i, c i * (κ * ((p : ℂ) ^ j i)⁻¹ * (p : ℂ) ^ ((m - j i) * (k - 1))) *
      seqV (p ^ (m - j i) * d i) a n) : False := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpow0 : ∀ t, p ^ t ≠ 0 := fun t => pow_ne_zero t hp0
  -- the components
  set A : ℕ → ℕ → ℂ := fun t n => ∑ i ∈ univ.filter (fun i => j i = t), c i * seqV (d i) a n
    with hAdef
  set μ : ℕ → ℂ := fun t => κ * ((p : ℂ) ^ t)⁻¹ * (p : ℂ) ^ ((m - t) * (k - 1)) with hμdef
  have hAP : ∀ t, IsPType p a (A t) := fun t =>
    IsPType.sum _ fun i _ => IsPType.smul (c i) (isPType_seqV hp hmul (hd i))
  have hAbig : ∀ t, m < t → ∀ n, A t n = 0 := by
    intro t ht n
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    have := hj i
    omega
  -- `s = ∑_t V_{p^t} A_t`
  have hsA : ∀ n, s n = ∑ t ∈ range (m + 1), seqV (p ^ t) (A t) n := by
    intro n
    rw [hs n]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (m + 1)) (g := j)
      (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hj i)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hAdef]
    simp only
    rw [seqV_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2.symm, seqV_smul, seqV_mul]
  -- the `W`-relation, componentwise
  have hWA : ∀ n, C * s n =
      ∑ u ∈ range (m + 1), seqV (p ^ u) (fun x => μ (m - u) * A (m - u) x) n := by
    intro n
    rw [hW n]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (m + 1)) (g := fun i => m - j i)
      (fun i _ => Finset.mem_range.mpr (by omega))]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [seqV_smul, hAdef]
    simp only
    rw [seqV_sum, Finset.mul_sum]
    have hfib : univ.filter (fun i => m - j i = u) = univ.filter (fun i => j i = m - u) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hj i; omega
    rw [hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j i = m - u := (Finset.mem_filter.mp hi).2
    rw [seqV_smul, seqV_mul, hμdef]
    simp only
    rw [hji, show m - (m - u) = u by omega]
    ring
  have hWrel : ∀ u ≤ m, ∀ n, n ≠ 0 → C * A u n = μ (m - u) * A (m - u) n := by
    have := seqV_component_unique hp m (fun u x => C * A u x - μ (m - u) * A (m - u) x)
      (fun u => by
        have h1 := (hAP u).smul C
        have h2 := (hAP (m - u)).smul (-μ (m - u))
        intro i n hn
        have := (h1.add h2) i n hn
        simp only at this ⊢
        rw [show C * A u (p ^ i * n) - μ (m - u) * A (m - u) (p ^ i * n) =
          C * A u (p ^ i * n) + -μ (m - u) * A (m - u) (p ^ i * n) by ring, this]
        ring)
      (by
        intro n _
        have e1 := hWA n
        rw [hsA n, Finset.mul_sum] at e1
        rw [← sub_eq_zero.mpr e1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [show (fun x => C * A u x - μ (m - u) * A (m - u) x) =
          (fun x => C * A u x + (-1) * (μ (m - u) * A (m - u) x)) by funext x; ring,
          seqV_add, seqV_smul, seqV_smul (p ^ u) (-1)]
        ring)
    intro u hu n hn
    exact sub_eq_zero.mp (this u hu n hn)
  -- `A_0(p n)`
  have hA0p : ∀ n, A 0 (p * n) = a p * A 0 n -
      (if b = 0 then (p : ℂ) ^ (k - 1) else 0) * seqV p (A 0) n := by
    intro n
    simp only [hAdef]
    rw [seqV_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seqV_smul]
    have hdi := hd i
    have key : seqV (d i) a (p * n) = a p * seqV (d i) a n -
        (if b = 0 then (p : ℂ) ^ (k - 1) else 0) * seqV p (seqV (d i) a) n := by
      have hcop : Nat.Coprime (d i) p :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdi)
      unfold seqV
      by_cases hdn : d i ∣ n
      · rw [ite_eq_left (hdn.mul_left p), ite_eq_left hdn, Nat.mul_div_assoc p hdn]
        by_cases hb : b = 0
        · rw [ite_eq_left hb, hgood hb]
          unfold seqV
          congr 2
          by_cases hpn : p ∣ n / d i
          · have hpn' : p ∣ n := hpn.trans (Nat.div_dvd_of_dvd hdn)
            rw [ite_eq_left hpn, ite_eq_left hpn', ite_eq_left ?_]
            · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
            · rw [Nat.dvd_div_iff_mul_dvd hpn', mul_comm]
              exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdn hpn'
          · rw [ite_eq_right hpn]
            by_cases hpn' : p ∣ n
            · rw [ite_eq_left hpn', ite_eq_right]
              intro h
              apply hpn
              rw [Nat.dvd_div_iff_mul_dvd hdn]
              rw [Nat.dvd_div_iff_mul_dvd hpn'] at h
              rwa [mul_comm]
            · rw [ite_eq_right hpn']
        · rw [ite_eq_right hb, zero_mul, sub_zero, hbad (by omega)]
      · rw [ite_eq_right fun h => hdn (hcop.dvd_of_dvd_mul_left h), ite_eq_right hdn]
        by_cases hb : b = 0
        · rw [ite_eq_left hb]
          by_cases hpn : p ∣ n
          · rw [ite_eq_left hpn, ite_eq_right]
            · ring
            · intro h
              apply hdn
              have := (Nat.dvd_div_iff_mul_dvd hpn).mp h
              exact dvd_of_mul_left_dvd this
          · rw [ite_eq_right hpn]; ring
        · rw [ite_eq_right hb]; ring
    rw [key]
    ring
  -- `U_p s = 0`, componentwise
  set β : ℂ := if b = 0 then (p : ℂ) ^ (k - 1) else 0 with hβdef
  set B : ℕ → ℕ → ℂ := fun t x => (if t = 0 then a p * A 0 x else 0) -
      (if t = 1 then β * A 0 x else 0) + A (t + 1) x
    with hBdef
  have hUrel : ∀ t ≤ m, ∀ n, n ≠ 0 → B t n = 0 := by
    refine seqV_component_unique hp (a := a) m B (fun t => ?_) ?_
    · intro i n hn
      simp only [hBdef]
      rw [hAP 0 i n hn, hAP (t + 1) i n hn]
      split_ifs <;> ring
    · intro n _
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e0 : B 0 = fun x => a p * A 0 x + A 1 x := by
        funext x; simp only [hBdef, ite_true, zero_ne_one, ite_false, sub_zero, zero_add]
      have e1 : B 1 = fun x => (-β) * A 0 x + A 2 x := by
        funext x; simp only [hBdef, one_ne_zero, ite_true, ite_false]; ring
      have e2 : ∀ t, B (t + 2) = A (t + 3) := by
        intro t; funext x; simp only [hBdef, show t + 2 ≠ 0 by omega, show t + 2 ≠ 1 by omega,
          ite_false, sub_zero, zero_add]
      have hz : seqV (p ^ (m' + 1)) (A (m' + 2)) n = 0 := by
        unfold seqV; split_ifs
        · exact hAbig _ (by omega) _
        · rfl
      have h3 : ∀ x : ℕ, x + 1 + 2 = x + 3 := fun x => by omega
      have lhs : ∑ t ∈ range (m' + 1 + 1), seqV (p ^ t) (B t) n =
          ∑ t ∈ range (m' + 1), seqV (p ^ (t + 1)) (A (t + 2)) n +
            (-β) * seqV p (A 0) n + (a p * A 0 n + A 1 n) := by
        rw [sum_range_succ', sum_range_succ', pow_zero, seqV_one, e0, zero_add, pow_one, e1,
          seqV_add, seqV_smul, sum_range_succ' (fun t => seqV (p ^ (t + 1)) (A (t + 2)) n) m']
        simp only [e2, zero_add, pow_one, h3]
        ring
      have rhs : s (p * n) = ∑ t ∈ range (m' + 1), seqV (p ^ (t + 1)) (A (t + 2)) n +
          (-β) * seqV p (A 0) n + (a p * A 0 n + A 1 n) := by
        rw [hsA, sum_range_succ', pow_zero, seqV_one, hA0p]
        simp only [seqV_pow_succ_mul hp.pos]
        rw [sum_range_succ', pow_zero, seqV_one,
          sum_range_succ (fun t => seqV (p ^ (t + 1)) (A (t + 2)) n) m', hz]
        simp only [zero_add]
        ring
      rw [lhs, ← rhs, hsp]
  -- evaluate at `n = 1`
  have hA01 : A 0 1 = 1 := by
    rw [← hs1, hsA, sum_range_succ', pow_zero, seqV_one,
      Finset.sum_eq_zero fun t _ => seqV_pow_of_not_dvd (by omega) _ (Nat.Prime.not_dvd_one hp),
      zero_add]
  have hU0 := hUrel 0 (by omega) 1 one_ne_zero
  have hU1 := hUrel 1 hm 1 one_ne_zero
  simp only [hBdef, ite_true, one_ne_zero, zero_ne_one, ite_false, sub_zero, zero_add, hA01,
    mul_one] at hU0 hU1
  have hA11 : A 1 1 = -a p := by linear_combination hU0
  have hA21 : A 2 1 = β := by
    simp only [zero_sub] at hU1; linear_combination hU1
  have hAhigh : ∀ t, 3 ≤ t → A t 1 = 0 := by
    intro t ht
    by_cases htm : t ≤ m + 1
    · have := hUrel (t - 1) (by omega) 1 one_ne_zero
      simp only [hBdef, show t - 1 ≠ 0 by omega, show t - 1 ≠ 1 by omega, ite_false, sub_zero,
        zero_add, show t - 1 + 1 = t by omega] at this
      exact this
    · exact hAbig t (by omega) 1
  have hμ0 : μ 0 ≠ 0 := by
    simp only [hμdef, pow_zero, inv_one, mul_one]
    exact mul_ne_zero hκ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp0))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  -- the top relation `C A_m(1) = μ_0 A_0(1)`
  have htop := hWrel m le_rfl 1 one_ne_zero
  rw [Nat.sub_self, hA01, mul_one] at htop
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · rcases Nat.lt_or_ge b 1 with hb1 | hb1
    · -- `b = 0`
      have hb : b = 0 := by omega
      have hm2 := hb0 hb
      rw [hβdef, ite_eq_left hb] at hA21
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · obtain rfl : m = 2 := by omega
        have hbot := hWrel 0 (by omega) 1 one_ne_zero
        rw [hA01, mul_one, show 2 - 0 = 2 by rfl, hA21] at hbot
        rw [hA21] at htop
        simp only [hμdef, Nat.sub_self, zero_mul, pow_zero, mul_one, Nat.sub_zero,
          inv_one] at hbot htop
        have h2 : κ * (((p : ℂ) ^ 2)⁻¹) * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (k - 1) =
            κ * (p : ℂ) ^ (2 * (k - 1)) := by rw [← htop, hbot]
        have h3 : ((p : ℂ) ^ 2)⁻¹ = 1 := by
          have hne : κ * (p : ℂ) ^ (2 * (k - 1)) ≠ 0 :=
            mul_ne_zero hκ (pow_ne_zero _ hpC)
          have : κ * (p : ℂ) ^ (2 * (k - 1)) * ((p : ℂ) ^ 2)⁻¹ = κ * (p : ℂ) ^ (2 * (k - 1)) := by
            linear_combination h2
          exact (mul_right_eq_self₀.mp this).resolve_right hne
        have : (p : ℂ) ^ 2 = 1 := by rw [← inv_inj, h3, inv_one]
        have : p ^ 2 = 1 := by exact_mod_cast this
        have := hp.one_lt
        nlinarith
      · rw [hAhigh m hm3, mul_zero] at htop
        exact hμ0 htop.symm
    · -- `b = 1`
      have hb : b = 1 := by omega
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        have hbot := hWrel 0 (by omega) 1 one_ne_zero
        rw [hA01, mul_one, show 1 - 0 = 1 by rfl, hA11] at hbot
        rw [hA11] at htop
        have hsq := hone hb
        simp only [hμdef, Nat.sub_self, zero_mul, pow_zero, mul_one, Nat.sub_zero, inv_one,
          pow_one, one_mul] at hbot htop
        -- `μ_0 = -C a_p = μ_1 a_p² = μ_1 p^{k-2}`
        have h2 : κ * (p : ℂ) ^ (k - 1) = κ * (p : ℂ)⁻¹ * (p : ℂ) ^ (k - 2) := by
          rw [← hsq, ← htop, hbot]; ring
        have h3 : (p : ℂ) ^ (k - 1) * p = (p : ℂ) ^ (k - 2) := by
          have := mul_left_cancel₀ hκ (h2.trans (by ring : κ * (p : ℂ)⁻¹ * (p : ℂ) ^ (k - 2) =
            κ * ((p : ℂ) ^ (k - 2) * (p : ℂ)⁻¹)))
          rw [this]; field_simp
        have h4 : p ^ (k - 1) * p = p ^ (k - 2) := by exact_mod_cast h3
        rw [← pow_succ] at h4
        have := Nat.pow_right_injective hp.two_le h4
        omega
      · have hAm : A m 1 = 0 := by
          rcases Nat.lt_or_ge m 3 with hm3 | hm3
          · obtain rfl : m = 2 := by omega
            rw [hA21, hβdef, ite_eq_right (by omega)]
          · exact hAhigh m hm3
        rw [hAm, mul_zero] at htop
        exact hμ0 htop.symm
  · -- `b ≥ 2`
    have hap := htwo hb2
    have hAm : A m 1 = 0 := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        rw [hA11, hap, neg_zero]
      · rcases Nat.lt_or_ge m 3 with hm3 | hm3
        · obtain rfl : m = 2 := by omega
          rw [hA21, hβdef, ite_eq_right (by omega)]
        · exact hAhigh m hm3
    rw [hAm, mul_zero] at htop
    exact hμ0 htop.symm


end AnalyticRankExpDecay

end
