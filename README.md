# Two Mirrors: Pell Gates, Pronic Pairing, and Settled Neighbours for Square and Doubled-Square Block Reversals

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 11 of 11 proved main results (100%)** and **all 11 of 11 abstract claims (100%)** with **zero external certificates** (`80` compared theorems in `Challenge.lean` / `Solution.lean`; `340/340` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), plus pure-kernel extensions to $n < g_{25} = 3{,}441{,}313{,}796{,}169{,}221{,}281$ and exact leak on $[1, 2{,}000{,}000]$.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/two-mirrors
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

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

- **[F. Alwani and F. Vivaldi**, *"Nonlinear Rotations on a Lattice"* ([F. Alwani and F. Vivaldi, "Nonlinear Rotations on a Lattice",) — [F. Alwani and F. Vivaldi, "Nonlinear Rotations on a Lattice",
- **[D. Eppstein**, *"Reflections in an octagonal mirror maze"* ([D. Eppstein, "Reflections in an octagonal mirror maze",) — [D. Eppstein, "Reflections in an octagonal mirror maze",
- *"[Coll, Giaquinto and Magnant,"* ([Coll, Giaquinto and Magnant,).
- *"Coll, Magnant and Wang, arXiv:1206.2705"* (`arXiv:1206.2705`).
- *"M. Lu, arXiv:2610.25547"* (`arXiv:2610.25547`).
- *"[Curien, Kozma, Sidoravicius and Tournier,"* ([Curien, Kozma, Sidoravicius and Tournier,).
- *"[OEIS A001108](https://oeis.org/A001108), the Pell levels."* ([OEIS A001108](https://oeis.org/A001108), the Pell levels.).
