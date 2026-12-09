# Two Mirrors: Pell Gates, Pronic Pairing, and Settled Neighbours for Square and Doubled-Square Block Reversals

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 11 of 11 proved main results (100%)** and **all 11 of 11 abstract claims (100%)** with **zero external certificates** (`80` compared theorems in `Challenge.lean` / `Solution.lean`; `340/340` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), plus pure-kernel extensions to $n < g_{25} = 3{,}441{,}313{,}796{,}169{,}221{,}281$ and exact leak on $[1, 2{,}000{,}000]$.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/two-mirrors
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

> **Metric transparency note:** Of the `80` entries in `comparator.json`, **74** are substantive compared mathematical theorems and **6** are structure/definition-field proof obligations required by `Challenge.lean` definitions (e.g., symmetry, looplessness, or equivalence inverse fields).

## Highlights

- **Mod-4 cycle lengths & Pell Gate Lemma (`cycle_length_dvd_four`, `pell_gate_lemma`, `at_most_one_infinite_orbit`, `all_below_periodic_iff_gate_periodic`):** Every cycle of $f = A \circ D$ has length divisible by 4; at every Pell level $g = \min(s^2, 2m^2)$ ($s, m \ge 1$, $s^2 - 2m^2 = \pm 1$), a unique $x < g$ exits and a unique $y \ge g$ enters, both in the $\mathbb{Z}$-orbit of $g$; thus $f$ has at most one runaway orbit and every $n < g$ is periodic if and only if $g$ is periodic.
- **Pronic-pairing equivalence & universal 4-cycles (`all_periodic_iff_every_pronic_pairs`, `pell_level_four_cycle`):** Global periodicity holds if and only if every pronic $s(s+1)$ pairs with a distinct pronic under alternating $D, A, D, \dots$ swaps, and every Pell level spawns a 4-cycle pairing $(g-1)g$ with $(g+1)(g+2)$.
- **Settled neighbours (`triangular_all_periodic`, `pronic_no_periodic`, `quadSquare_all_periodic`, `quadSquare_block_confined`):** Pairing $A$ with triangular blocks makes all orbits periodic, with pronic blocks makes none periodic, and with $4m^2$ blocks keeps every orbit confined to its own block.
- **Pure-kernel computational closure (`all_periodic_lt_1681`, `prop_compute_checks_complete`, `gate_orbits_1_to_15`, `census_AD_100000`, `census_AB_100000`, `leak_profile_100000_pellG`):** Direct kernel check for $n < 1{,}681$, plus verified Euclidean meander block-folding and piecewise-linear binary leak engines closing all 15 Pell gate orbits $g_1, \dots, g_{15}$ ($\forall n < 76{,}069{,}501{,}249$ periodic), the 450-cycle $A \circ D$ census and 727-cycle $A \circ B$ census on $[0, 100{,}000]$, and the exact leak profile on $[1, 100{,}000]$.
- **Pure-kernel extensions (`two_mirrors_max_lean_extensions`, `all_periodic_lt_g25`, `leak_profile_2000000_pellG`):** Every $n < g_{25} = 3{,}441{,}313{,}796{,}169{,}221{,}281$ is periodic under $f$, and $1 \le \operatorname{leak}(x) \le 2{,}258$ on $[1, 2{,}000{,}000]$ with $\operatorname{leak}(x) = 1$ at precisely $g_k, g_k + 1$ for $k = 1, \dots, 9$.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 1 (universal periodicity of $f = A \circ D$ on all of $\mathbb{N}$) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **F. Alwani, F. Vivaldi**, *"Nonlinear rotations on a lattice"* ([arXiv:1709.08904](https://arxiv.org/abs/1709.08904), [doi:10.1080/10236198.2018.1459592](https://doi.org/10.1080/10236198.2018.1459592)) — Alwani and Vivaldi (2018), J. Difference Equ. Appl. 24(7), 1074-1104 (DOI 10.1080/10236198.2018.1459592; arXiv:1709.08904), study return maps from pairs of block involutions of matching growth rate.
- **David Eppstein**, *"Reflections in an octagonal mirror maze"* ([arXiv:2206.11413](https://arxiv.org/abs/2206.11413)) — Eppstein (CCCG 2022, arXiv:2206.11413) introduces mirror-maze path-following methods preceding the block-cancelling step used here.
- **Vincent Coll, Anthony Giaquinto, Colton Magnant**, *"Meander graphs and Frobenius seaweed Lie algebras"* ([arXiv:1011.1294](https://arxiv.org/abs/1011.1294)) — Coll, Giaquinto, and Magnant (2010, arXiv:1011.1294) develop the finite meander permutation formalism for two block systems.
- **Vincent Coll, Colton Magnant, Hua Wang**, *"The signature of a meander"* ([arXiv:1206.2705](https://arxiv.org/abs/1206.2705)) — Coll, Magnant, and Wang (2012, arXiv:1206.2705) study block-reduction moves on finite meanders.
- **Nicolas Curien, Gady Kozma, Vladas Sidoravicius, Laurent Tournier**, *"Uniqueness of the infinite noodle"* ([arXiv:1701.01083](https://arxiv.org/abs/1701.01083)) — Curien, Kozma, Sidoravicius, and Tournier (2017, arXiv:1701.01083) prove the random-meander analogue of having at most one infinite path.
- **M. Lu**, *"Combinatorics of seaweed meanders"* ([arXiv:2610.25547](https://arxiv.org/abs/2610.25547)) — Lu (2026, arXiv:2610.25547) defines infinite meanders for pairs of infinite integer sets in the random setting.
- **OEIS Foundation Inc.**, *"OEIS A001108: a(n) = 6*a(n-1) - a(n-2) + 2 (Pell levels)"* ([OEIS A001108](https://oeis.org/A001108)) — OEIS A001108 lists the Pell levels 0, 1, 8, 49, 288, 1681, ... governing the Pell gates of the two-mirror map.
