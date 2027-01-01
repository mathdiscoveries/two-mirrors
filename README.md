# Pell Gates and Cycle Lengths in Two Mirrors

Periodicity for n < g_1000 relies on the reported external computation at that gate. The Lean proof covers n < g_25.

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 11 of 11 unconditionally proved main results (100%)** and **all 11 of 11 tracked proved claims in the abstract (100%)** with **zero external certificates** (`81` compared theorems in `Challenge.lean` / `Solution.lean` — `75` substantive theorems plus `6` structure/definition-field proof obligations required by `Challenge.lean`: `fEquiv_left_inv`, `fEquiv_right_inv`, `fTriEquiv_left_inv`, `fTriEquiv_right_inv`, `compPerm_left_inv`, and `compPerm_right_inv`; `#print axioms` on the `347` public theorems and lemmas explicitly listed in `TwoMirrors/Verify.lean`, zero `sorry` in `Solution.lean` and the library, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), plus pure-kernel extensions to $n < g_{25} = 3{,}441{,}313{,}796{,}169{,}221{,}281$ and exact leak on $[1, 2{,}000{,}000]$.

The verification manifest classifies five results as witnessed, five as closed and one as an implication. The three selected witnesses give the return of 0 after four steps, the Pell pair (1, 1) and the instance 0 < 1681. Three results share the Pell witness. Other sanity examples do not enter this tally. Corollary 4 (`at_most_one_infinite_orbit`) holds unconditionally as an implication. Its two nonperiodicity hypotheses are jointly satisfiable for some inputs exactly when Conjecture 1 fails, since the inputs may coincide.

The December 10 search record (`searches/evidence/litsearch.md`, line 3) misstates the first Pell levels. In increasing order they are 1, 8, 49, 288 and 1681 (OEIS A001108). The OEIS query on line 18 used 1,17,97,1681. Neither 17 nor 97 is a Pell level, and 1681 is the fifth. That query gives no evidence for the sequence.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/two-mirrors
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Mod-4 cycle lengths & Pell Gate Lemma (`cycle_length_dvd_four`, `pell_gate_lemma`, `at_most_one_infinite_orbit`, `all_below_periodic_iff_gate_periodic`):** Every cycle of $f = A \circ D$ has length divisible by 4; at every Pell level $g = \min(s^2, 2m^2)$ ($s, m \ge 1$, $s^2 - 2m^2 = \pm 1$), a unique $x < g$ exits and a unique $y \ge g$ enters, both in the $\mathbb{Z}$-orbit of $g$; thus $f$ has at most one runaway orbit (Corollary 4, proved unconditionally as an implication without assuming failure of open Conjecture 1, while existence of a non-periodic witness satisfying its antecedent is equivalent to `¬ TwoMirrors.Conjecture1GlobalPeriodicity`, likewise for `infinite_orbit_has_unique_pronic` and `at_most_one_unpaired_pronic`) and every $n < g$ is periodic if and only if $g$ is periodic.
- **Pronic-pairing equivalence & universal 4-cycles (`all_periodic_iff_every_pronic_pairs`, `pell_level_four_cycle`, `pellG_four_cycle_full`):** Global periodicity holds if and only if every pronic $s(s+1)$ pairs with a distinct pronic under alternating $D, A, D, \dots$ swaps, and every Pell level spawns a 4-cycle pairing $(g-1)g$ with $(g+1)(g+2)$.
- **Settled neighbours (`triangular_all_periodic`, `pronic_no_periodic`, `quadSquare_all_periodic`, `quadSquare_block_confined`):** Pairing $A$ with triangular blocks makes all orbits periodic, with pronic blocks makes none periodic, and with $4m^2$ blocks keeps every orbit confined to its own block.
- **Pure-kernel computational closure (`all_periodic_lt_1681`, `prop_compute_checks_complete`, `gate_orbits_1_to_15`, `census_AD_100000`, `census_AB_100000`, `leak_profile_100000_pellG`):** Kernel-computed returns of the first five gates $1, 8, 49, 288, 1{,}681$ (periods $4, 28, 28, 128, 92$, e.g. $f^{92}(1{,}681) = 1{,}681$), after which gate reduction (`all_below_periodic_iff_gate_periodic`) proves every $n < 1{,}681$ periodic; verified Euclidean meander block-folding certificates closing all 15 Pell gate orbits $g_1, \dots, g_{15}$ (indexing $g_k = \mathrm{pellG}(k-1)$, so $g_1 = 1$ and $g_5 = 1{,}681$), after which gate reduction at $g_{15}$ proves every $n < 76{,}069{,}501{,}249$ periodic (`all_periodic_lt_g15`); a verified piecewise-linear binary leak engine; the 450-cycle $A \circ D$ census and 727-cycle $A \circ B$ census on $[0, 100{,}000]$, and the exact leak profile on $[1, 100{,}000]$.
- **Pure-kernel extensions (`two_mirrors_max_lean_extensions`, `all_periodic_lt_g25`, `leak_profile_2000000_pellG`):** Every $n < g_{25} = 3{,}441{,}313{,}796{,}169{,}221{,}281$ is periodic under $f$ (the gate $g_{25}$ itself is shown periodic by a 1,531-step right-half meander certificate and the Right-Only Periodicity Theorem, `isPeriodic_pellG_24`, and gate reduction at $g_{25}$ then covers every smaller $n$), and $1 \le \operatorname{leak}(x) \le 2{,}258$ on $[1, 2{,}000{,}000]$ with $\operatorname{leak}(x) = 1$ at precisely $g_k, g_k + 1$ for $k = 1, \dots, 9$.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 1 (universal periodicity of $f = A \circ D$ on all of $\mathbb{N}$) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Fairuz Alwani and Franco Vivaldi**, *"Nonlinear rotations on a lattice"*, *Journal of Difference Equations and Applications* 24 (2018), no. 7, 1074–1104 ([DOI](https://doi.org/10.1080/10236198.2018.1459592), [arXiv:1709.08904](https://arxiv.org/abs/1709.08904)) — Lattice rotation dynamics related to the block-reversal maps.
- **David Eppstein**, *"Reflections in an octagonal mirror maze"*, *Proc. 34th Canadian Conference on Computational Geometry (CCCG 2022)* ([arXiv:2206.11413](https://arxiv.org/abs/2206.11413)) — Mirror-maze reflection dynamics, cited as background.
- **Vincent Coll, Anthony Giaquinto, and Colton Magnant**, *"Meander graphs and Frobenius seaweed Lie algebras"* ([arXiv:1011.1294](https://arxiv.org/abs/1011.1294)) — Finite meander permutation formalism for two finite block-reversal systems.
- **Vincent Coll, Colton Magnant, and Hua Wang**, *"The signature of a meander"* ([arXiv:1206.2705](https://arxiv.org/abs/1206.2705)) — Meander signatures, cited as background.
- **Maximus Lu**, *"Combinatorics of Seaweed Meanders"* ([arXiv:2610.25547](https://arxiv.org/abs/2610.25547)) — Seaweed meander combinatorics, cited as background.
- **Nicolas Curien, Gady Kozma, Vladas Sidoravicius, and Laurent Tournier**, *"Uniqueness of the infinite noodle"* ([arXiv:1701.01083](https://arxiv.org/abs/1701.01083)) — Random-meander analogue: at most one infinite path.
- **OEIS Foundation Inc.**, [*OEIS A001108*](https://oeis.org/A001108) — The Pell levels `0, 1, 8, 49, 288, 1681, ...`; this package indexes the positive levels as `g_k = pellG (k - 1)`, so `g_1 = 1` and `g_5 = 1681`.
- **A. Karnauhova and S. Liebscher**, *"Connected components of meanders: I. Bi-rainbow meanders"*, preprint (2015) ([arXiv:1504.03099](https://arxiv.org/abs/1504.03099)) — Full text read (arXiv PDF); component-counting structure of finite bi-rainbow meanders cited as background in Section 6 of the companion paper.
- **M. Lapointe**, *"Number of orbits of discrete interval exchanges"*, *Discrete Math. Theor. Comput. Sci.* 21 (2019), no. 3, article 4951 ([DOI](https://doi.org/10.23638/DMTCS-21-3-17), [arXiv:1810.13000](https://arxiv.org/abs/1810.13000)) — Full text read (arXiv v3 / DMTCS PDF); symmetric discrete interval exchanges and orbit counts cited as background in the companion paper.
- John A. G. Roberts, Franco Vivaldi, "A combinatorial model for reversible rational maps over finite fields" ([arXiv:0905.4135](https://arxiv.org/abs/0905.4135)).
- Michael Lugo, "The cycle structure of compositions of random involutions" ([arXiv:0911.3604](https://arxiv.org/abs/0911.3604)).
- Nancy Guelman, Isabelle Liousse, "Reversible Maps and Products of Involutions in Groups of IETS" ([arXiv:1907.01808](https://arxiv.org/abs/1907.01808)).
- Valentin Féray, Paul Thévenin, "Components in meandric systems and the infinite noodle" ([arXiv:2201.11572](https://arxiv.org/abs/2201.11572)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
