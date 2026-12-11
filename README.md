[![](logo.svg)](https://axiommath.ai/)

# Exponential Tails for Analytic Ranks of Quadratic Twists

This is a Lean formalization of Theorem 1.1 and Corollary 1.2 of *Exponential tails for analytic ranks of quadratic twists* by Jesse Thorner.

## Main Results

Let $`f`$ be a normalized primitive holomorphic Hecke newform of even weight $`k \geq 2`$, level $`q \geq 1`$ and trivial nebentypus. For $`D \geq 1`$ let

```math
\mathcal{F}(D) = \{\Delta \in \mathbb{Z} : \Delta \text{ is a fundamental discriminant},\ D \leq |\Delta| \leq 2D\},
```

and for $`\Delta \in \mathcal{F}(D)`$ let $`r_{f,\Delta}`$ be the order of vanishing at the central point $`s = 1/2`$ of the $`L`$-function of the primitive newform attached to the quadratic twist $`f \otimes \chi_\Delta`$. Put $`c = 2^{-31} \cdot 3^{-2}`$. Assuming the Ramanujan–Petersson bound for holomorphic cusp forms on $`\Gamma_0(N)`$, there is a constant $`C_f > 0`$, depending only on $`f`$, such that:

**Theorem 1.1.** For all $`D \geq 3`$ and $`R \geq 1`$,

```math
\#\{\Delta \in \mathcal{F}(D) : r_{f,\Delta} \geq R\} \leq C_f\, D\, e^{-cR}.
```

**Corollary 1.2.** For all $`D \geq 3`$,

```math
\sum_{\Delta \in \mathcal{F}(D)} e^{c\, r_{f,\Delta}/2} \leq C_f\, D,
```

and for all $`D \geq 3`$ and all real $`p \geq 1`$, with $`C_f`$ independent of $`p`$,

```math
\sum_{\Delta \in \mathcal{F}(D)} r_{f,\Delta}^{\,p} \leq C_f\, D\, \Gamma(p+1)\, c^{-p}.
```

Deligne's theorem is taken as a hypothesis: if $`f \in S_k(\Gamma_0(N))`$ with $`k \geq 2`$ has $`a_f(1) = 1`$ and is an eigenform of every $`T_p`$ with $`p \nmid N`$, then $`|a_f(p)| \leq 2p^{(k-1)/2}`$ for every prime $`p \nmid N`$. It is stated as `AnalyticRankExpDecay.RamanujanPetersson`, exactly as the theorem `RamanujanPeterssonGeneral.ramanujan_petersson` that [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson) proves on another version of Lean and Mathlib. (We plan on eliminating this hypothesis upon the release of Lean v4.37.0.) Every other literature result that the paper requires is proved here, among them the theory of primitive quadratic twists of newforms (Atkin–Li), the analytic continuation and convexity bound of the symmetric-square $`L`$-function (Shimura), the Rankin–Selberg zero-free region, and Li's local Euler factor computations.

The formal proof uses only Lean's three standard axioms: `propext`, `Quot.sound`, and `Classical.choice`.

See [§Formal Challenge](#formal-challenge) for the formal statement and verification instructions.

## Dependencies

This project depends on:

* [Mathlib](https://github.com/leanprover-community/mathlib4).
* [Tau Ceti](https://github.com/TauCetiProject/TauCeti).
* [PrimeNumberTheoremAnd](https://github.com/AxiomMath/PrimeNumberTheoremAnd).

It also includes code adapted from:

* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): Rankin–Selberg unfolding and continuation, lattice theta functions, and Shimura's theta multiplier.
* [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT): geometric Frobenius elements.
* [tomdif/RamanujanLean](https://github.com/tomdif/RamanujanLean): Stirling bounds for ratios of Gamma functions, the Phragmén–Lindelöf principle in the form used here, and convexity bounds for Hecke $`L`$-functions.
* [michael-haufschild-gib/rh-formal-atlas](https://github.com/michael-haufschild-gib/rh-formal-atlas): bounds for the completed zeta function on vertical strips.
* [xiyin137/OSreconstruction](https://github.com/xiyin137/OSreconstruction): Osgood's lemma for separately holomorphic functions.
* Tau Ceti, at a newer revision than the pinned one: the Fourier transform of inverse powers.

## Formal Challenge

[Challenge/Challenge.lean](Challenge/Challenge.lean) states the three results as `AnalyticRankExpDecay.analytic_rank_exp_decay`, `AnalyticRankExpDecay.exponential_rank_moment` and `AnalyticRankExpDecay.rank_moments`. It contains the definitions they use (newforms, fundamental discriminants and the Kronecker symbol, primitive quadratic twists and their $`L`$-functions, the analytic rank, the tail count and the rate $`c`$, and the Ramanujan–Petersson hypothesis), repeated verbatim from [AnalyticRankExpDecay/Basic.lean](AnalyticRankExpDecay/Basic.lean). [Solution/Solution.lean](Solution/Solution.lean) proves the three theorems.

To build:

```sh
lake exe cache get
lake build
```

To run comparator:

```sh
lake comparator --config comparator.json
```
