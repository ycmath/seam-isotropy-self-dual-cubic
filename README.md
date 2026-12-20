# Self-Dual Code Classification of Cubic T-Count Floors and Measurement-Free Hadamard Seam Rigidity

**Won Chul Yang** — public edition v1.0 (2026) *(AI-collaborative release)*

DOI: [10.5281/zenodo.25457840](https://doi.org/10.5281/zenodo.25457840) *(Concept DOI; canonical series index **#29**)*

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Building on [#16 `weyl-chart-boundary-identification` (Concept DOI `10.5281/zenodo.24722581`)](https://doi.org/10.5281/zenodo.24722581), [#17 `weyl-chart-multiseam-gauges` (Concept DOI `10.5281/zenodo.25030085`)](https://doi.org/10.5281/zenodo.25030085), and [#23 `cubic-weyl-dual-rail-defect` (Concept DOI `10.5281/zenodo.25265366`)](https://doi.org/10.5281/zenodo.25265366), this release addresses Mazumder's Open Problems 4 and 5, Supplement Open Problem 3, and the all-$n$ line-cubic conjecture (`arXiv:2610.01024v3`).  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (core Lean 4 only — **no `mathlib`, zero `sorry`, zero `native_decide`, zero `Classical.choice`**)

---

## Overview

For diagonal third-level Clifford-hierarchy unitaries $U \in \mathcal{C}_3$, Mazumder (`arXiv:2610.01024v3`) introduced an efficiently computable isotropy floor $\mathrm{floor}(U) \le \delta(U)$ bounding the exact Hadamard-free $\{\mathrm{CNOT}, T\}$ $T$-count $\delta(U)$ in terms of the stabilizer nullity $\nu(U) = n - d^*$ and quadratic moment rank $r$: $\mathrm{floor}(U) = 2\nu(U) - r$ in general and $2\nu(U) + 1$ for non-Clifford pure-cubic gates. This release resolves two core open directions:

1. **Self-Dual Code Classification of OP5, All-$n$ Line Cubics, and Slice-Rank Weight Obstructions (`BitSpace`, `ParityMoments`, `RectGaussian`, `SelfDualEmbedding`, `LineCubicAllN`, `SliceRankGriesmer`, `TriorthogonalBridge`, `WitnessCerts`):**
   - **Universal Oddness (Theorem 3.1):** Every non-Clifford pure-cubic gate $U_f$ on $n \ge 3$ qubits has odd $\delta(U_f)$, so $\Delta_{\mathrm{OP5}}(U_f) = \delta(U_f) - (2\nu(U_f) + 1) \in 2\mathbb{Z}_{\ge 0}$.
   - **Grand Self-Dual Code Embedding & Universal Slice Rank (Lemma 3.2, Theorem 3.3, Proposition 3.5):** Every binary $[2m, m]$ self-dual code $\widetilde{\mathcal{C}}$ induces a canonical, puncture-independent alternating $3$-form $\overline{T}_{\widetilde{\mathcal{C}}}$ on $\widetilde{\mathcal{C}} / \langle \mathbf{1}_{2m} \rangle \cong \mathbb{F}_2^{m-1}$, non-degenerate iff $\widetilde{\mathcal{C}}$ is indecomposable (forcing $d \ge 4$ for $m \ge 2$), with exact slice-rank identity $\operatorname{rank}_{\mathbb{F}_2} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = w - 2 \dim \widetilde{\mathcal{C}}[S]$. For every $k \ge 0$, $\delta(U_f) \le 2\nu + 1 + 2k$ holds iff $T_{\bar{f}} \cong \overline{T}_{\widetilde{\mathcal{C}}}|_{H^3}$ for a $[2\nu + 2 + 2k, \nu + 1 + k]$ self-dual code $\widetilde{\mathcal{C}}$ and codimension-$k$ subspace $H$ (with $d(\widetilde{\mathcal{C}}) \ge 4$ automatic for every realizing code at the exact minimum $k = \Delta_{\mathrm{OP5}}/2$), and exact floor attainment $\delta(U_f) = 2\nu + 1$ holds iff $\widetilde{\mathcal{C}}$ is an indecomposable $[2\nu + 2, \nu + 1, \ge 4]$ self-dual code.
   - **Exact Censuses, Complete $n = 7$ $\delta$-Atlas, and Golay Gates (Fact 3.4, Corollary 3.6):** Exact Pless-mass-certified enumeration across $2m = 8, \dots, 20$ ($13$ indecomposable codes, all $13$ producing pairwise distinct cubic orbits), complete exact-$T$-count and OP5-defect atlas across all $11$ nonzero orbits at $n = 7$ ($5$ tight, $6$ strict, sum $2^{35} - 1$), new non-forest/non-line/non-factorizable tight $n = 9$ gate from Pless $j_{20} = (d_4^5)^+$, and equal-coordinate subtracted / extended Golay tight gates $g_{22}$ ($n = 10, \delta = 21$) and $\mathcal{G}_{24}$ ($n = 11, \delta = 23$) with $\mathrm{low}(f) = 0$.
   - **All-$n$ Line Cubic, Slice-Rank Weight Lemma, Exact Digit-Sum $\Omega(n)$ Separation, and Triorthogonal Bridge (Theorems 4.1 & 4.5, Lemma 4.2, Propositions 4.3 & 4.6, Fact 4.4):** Constructive two-step parity induction proves $\delta(U_{f_n}) = 2n + 1$ for all $n \ge 5$; $\operatorname{wt}(Ya) \ge \operatorname{rank} T(a) + 2$ yields closed-form MacWilliams obstructions ($A_4 \ge 10$ at $n = 6$, $A_4 \ge 9$ at $n = 7$), spectral insufficiency at $n = 8$ via $W_{\mathrm{cross,ext}}$, and the infinite field-trace family $C^{(k)}$ ($n = 3k$) with exact Griesmer sum $g(k) = 7k + 1 - s_2(k)$ and $\Delta_{\mathrm{OP5}} \ge 2\lceil(k - s_2(k))/2\rceil = \Omega(n)$; isotropic subspaces match triorthogonal subcodes of $\operatorname{im}(Y)$ and $2$-isotropic planes obey $Y(W)^{\star 2} \subseteq \mathcal{C}_p$ at $t = 2n + 1$.

2. **Measurement-Free Internal Hadamards: Strata $(3, 1)$, $(4, 1)$, and Ordered Rank-$1$ Bipartite Seams (`Z8Ring`, `BucketSplice`, `QuadSplitting`, `WireRankAndStrata`, `OP4Witnesses`):**
   - **Wire-Rank Monotonicity & $(3, 1)$ Unconditional Strong OP4 (Theorems 5.1, 5.3, 5.5, Lemmas 5.2, 5.4):** Wire ranks satisfy $1 = k_1 \le \dots \le k_h = \rho_G$ ($k_{j+1} - k_j \in \{0, 1\}$), collapsing every $(h, 1)$ circuit to a $1$-qubit $\mathbb{Z}[\zeta_8]$ transfer chain. At $(3, 1)$ for rank-$2$ interference ($k = 1$), joint Gram-rank counting gives the sharp bounds $t \ge 2\nu + 5$ (pure-cubic, Witness B: $n = 3, t = 11$) and $t \ge \mathrm{floor}(U) + 4$ (general $\mathcal{C}_3$), and the constructive four-bucket parity splice establishes $\delta(\kappa) \le N_{\mathrm{ker}}$ and $t \ge \delta(U)$ unconditionally for all $n, a, U$.
   - **Complete All-$n$ Classification of $(4, 1)$ (Proposition 6.1, Lemma 6.2, Theorems 6.3, 6.4):** All $56$ pointwise transfer solutions split into three parity patterns; Affine XOR-Shift, the Universal Quadratic-Product Splitting Lemma, an exact nonconstant-affine switch identity, and a three-affine hybrid splice prove $t \ge \delta(U)$ everywhere outside the rank-$4$ degree-$4$ cancellation regime ($a_i = 1, k = 2$), while a $K_3$-parity obstruction kills $k \ge 3$ when $a_2 = 1$ (Case 1) or $a_1 = 1$ (Case 2) for all $n$. At $k = 2$, joint Gram-rank bounds give sharp inequalities $t \ge 2\nu + 7$ / $\mathrm{floor} + 6$ (Pfaffian $0$) and $t \ge 2\nu + 11$ / $\mathrm{floor} + 10$ (Pfaffian $1$) (attained by four $n = 6$ witnesses at $t = 19, 16, 23, 18$) — proving unconditional Weak OP4 for every $(4, 1)$ circuit — and a three-translation rank-$4$ splice gadget proves $t \ge \delta(U) - 2$ universally.
   - **Intrinsic Ordered Bipartite Seam Theorem & Exhaustive Ancilla Audits (Lemma 7.1, Theorem 7.2, Corollary 7.3, Fact 7.4):** For any two ordered commuting Pauli-gadget layers $(A, B)$, the intrinsic cross-commutation rank $s(A, B)$ equals $\min r(C_{\mathrm{mid}})$ over frames diagonalizing $(A, B)$, and $s(A, B) \le 1$ implies $t \ge \delta(U)$ unconditionally for arbitrary $h, a, n, U$. Exhaustive $\mathbb{Z}[\zeta_8]$ audits of all $X$-first ($1{,}086$) and $Z$-first ($1{,}086$) non-commuting $1$-ancilla words ($t_{\mathrm{anc}} = 2, \dots, 7$) prove strict $+2$ tax $\delta(U_{\mathrm{anc}}) \le t_{\mathrm{anc}} - 2$ (hence $\delta(U) \le t - 2$), alongside the complete $1{,}040$-tensor rank-$2$ $(3, 1)$ RM census ($\max = -4$).

---

## Repository Layout

```text
seam-isotropy-self-dual-cubic/
├── .gitattributes                          # Enforces LF line endings on text/frozen/log/JSON
├── CITATION.cff
├── LICENSE
├── LICENSE-text
├── README.md
├── lean/
│   └── seamisotropy/
│       ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│       ├── lakefile.toml                   # Core Lean 4 only (zero external deps)
│       ├── SeamIsotropy.lean               # Root re-export (25 lines)
│       ├── axcheck.lean                    # #print axioms audit over all 804 public decls + dynamic env sweep
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── SeamIsotropy/                   # 13 submodules (13,078 lines; 13,103 incl. root)
│           ├── BitSpace.lean
│           ├── ParityMoments.lean
│           ├── RectGaussian.lean
│           ├── SelfDualEmbedding.lean
│           ├── LineCubicAllN.lean
│           ├── SliceRankGriesmer.lean
│           ├── TriorthogonalBridge.lean
│           ├── WitnessCerts.lean
│           ├── Z8Ring.lean
│           ├── BucketSplice.lean
│           ├── QuadSplitting.lean
│           ├── WireRankAndStrata.lean
│           └── OP4Witnesses.lean
├── verification/
│   ├── run_all.py                          # Deterministic 6-script runner & --verify gate
│   ├── verify_self_dual_op5.py
│   ├── verify_tight_census_golay.py
│   ├── verify_line_cubic_and_defect.py
│   ├── verify_op4_z8_transfer.py
│   ├── verify_op4_strata_splices.py
│   ├── verify_op4_one_ancilla.py
│   ├── frozen/                             # 6 deterministic LF frozen replay outputs
│   ├── certificates/
│   │   └── fact_summary.json               # Frozen machine-readable Fact 1–6 summary
│   └── independent/
│       └── rebuild_facts.py                # Clean-room independent Fact 1–6 rebuild
└── paper/
    ├── paper.tex                           # Thin modular LaTeX root (7-bit ASCII)
    ├── references.bib                      # Verified primary references & Concept DOIs
    ├── sections/                           # 10 modular section files (00..08 + Appendix A)
    ├── build_paper.py                      # Deterministic 2x temp-dir PDF builder, physical-xref AST verifier & --self-test
    ├── verify_paper_numbers.py             # Whole-block positional table, math, figure, Markdown, aux & Lean gate (34 mutations)
    ├── number_manifest.json                # Frozen positional manifest (8 tables, 90 math_blocks, 6 claims, 3 figs, 103 decls, 14 Lean digests)
    ├── paper.md                            # Synced UTF-8 Markdown synopsis of paper.pdf
    └── paper.pdf                           # Authoritative reproducible 48-page PDF manuscript
```

---

## Verification Status

- **Lean 4 (`leanprover/lean4:v4.35.0`):** Pure core Lean 4 only — zero `mathlib`, zero `sorry`, zero `admit`, zero `native_decide`, zero user `axiom` declarations, and **zero `Classical.choice`**. Across **13** library submodules (`13,078` lines) plus the root re-export `SeamIsotropy.lean` (`25` lines), the library comprises **`13,103` lines** excluding `axcheck.lean`, building cleanly (`lake clean && lake build`, `16/16` targets, `0` errors, `0` warnings). The frozen audit `lean/seamisotropy/axcheck.lean` checks **all `804` public declarations** (`479` public theorems plus `325` public definitions, structures, and types): **`345`** axiom-free, **`118`** within `[propext]`, **`16`** within `[Quot.sound]`, and **`325`** within `[propext, Quot.sound]`, followed by a dynamic environment-wide `Lean.collectAxioms` sweep across all **`2,507`** `SeamIsotropy.*` public, private, and compiler-auxiliary declarations verifying exact bijection with the listed public inventory and confirming zero disallowed axioms (`axcheck.log` `54,329` B, SHA-256 `1421d00a7ff2f9c34632a7209ad78068acd94631851e54cc425d4db72c137362`). See Appendix A of `paper/paper.pdf` for the complete `K` / `K+T` / `R` theorem-to-Lean crosswalk.
- **Exact Python Replays & Clean-Room Facts:** Six standalone stdlib-only Python scripts (`int` and `fractions.Fraction`, zero floats, zero `assert`, executed under `PYTHONOPTIMIZE=1 python -B -X utf8 -W error`) pass `python -B -X utf8 verification/run_all.py --verify` (`6/6 [MATCH]` against `verification/frozen/` plus exact `verification/certificates/fact_summary.json`, `53,594` B, SHA-256 `6eeb7dee8ad525633c641769498add426338bf151da9247b5a53353536acb3aa`). The independent clean-room script `verification/independent/rebuild_facts.py` recursively matches 100% of keys, types, and values across all `6/6` computational Facts (strict `int` type enforcement rejecting `bool`, zero skipped fields).
- **Reproducible PDF Manuscript, Structural Verifier & Number Gate:** `paper/paper.pdf` (the authoritative full manuscript: `48` pages, `706,711` B, SHA-256 `988fe1480f09c00999808fae504945cf7b2e705aede269162b9684ce6a05496b`, built with `MiKTeX-pdfTeX 4.26 (MiKTeX 26.2)`) builds byte-identically from one immutable temporary source snapshot (`SOURCE_DATE_EPOCH=1797638400`, `FORCE_SOURCE_DATE=1`; exact PDF byte equality holds on matching TeX engine and font binaries, while structural/log/AST verification is distribution-independent), with `0` overfull/underfull boxes, `0` LaTeX font warnings or missing-character diagnostics, `0` undefined references or citations, `0` BibTeX warnings across both build runs, `0` `??` tokens, `16/16` embedded Type 1 fonts (`0` Type 3), `31` ordered outline bookmarks, `239` named destinations, `361` distinct page GoTo links, `35` URI links, and `392` resolved named GoTo references (`paper/paper.md` provides a synced Markdown synopsis). The positional number gate `paper/verify_paper_numbers.py --mutate` verifies all `8` bound tables (including live Table 3 full-column $n = 7$ atlas with witness codes, Table 4 full-spectrum tight census, Table 6 unitary witnesses and $X$-first/$Z$-first/excess $1$-ancilla audit, and Table 7 crosswalk status and axiom profiles against `fact_summary.json` and `axcheck.log`), `90` complete line-exact mathematical statements/equations/proofs and whole-section digests across all `10` manuscript sections, `6` ordered claim groups, `3` full TikZ+caption figure digests (including live Figure 2 Griesmer and $\mathrm{fl}_{\mathrm{MW}}$ verification), ordered 1-to-1 `axcheck.lean`/`axcheck.log` equivalence (incl. `import SeamIsotropy` and sweep-body digest), SHA-256 digests of all `14` `.lean` source files, `paper.tex`/`references.bib`/`README.md` digests, structural `paper/paper.md` GFM table/crosswalk/command checks, and `103` Lean crosswalk declarations, rejecting `34/34` in-memory mutations with zero disk writes. `paper/build_paper.py --self-test` rejects `39/39` in-memory physical-xref, PDF 1.7 AST, log-warning, font, path-leak, and CLI guardrail regressions, and `paper/build_paper.py --compile-only` verifies byte-identical PDF reproduction without overwriting `paper/paper.pdf`.

To rebuild and verify everything locally from the repository root:

```sh
cd lean/seamisotropy && lake build && lake env lean axcheck.lean
cd ../..
python -B -X utf8 verification/run_all.py --verify
python -B -X utf8 verification/independent/rebuild_facts.py
python -B -X utf8 paper/verify_paper_numbers.py --mutate
python -B -X utf8 paper/build_paper.py --self-test
python -B -X utf8 paper/build_paper.py --compile-only
```

---

## Companion Releases

- *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart* (#16):
  https://github.com/ycmath/weyl-chart-boundary-identification (Concept DOI `10.5281/zenodo.24722581`)
- *Multi-Seam Weyl-Chart Minimax Complexity, Symplectic Bruhat Stratification, and Tied-Library Nonlocal Gauge Collapse* (#17):
  https://github.com/ycmath/weyl-chart-multiseam-gauges (Concept DOI `10.5281/zenodo.25030085`)
- *Cubic Weyl-Chart Compilation and Collision Defect in Dual-Rail Operator Holography* (#23):
  https://github.com/ycmath/cubic-weyl-dual-rail-defect (Concept DOI `10.5281/zenodo.25265366`)

---

## Authorship & Provenance

Won Chul Yang (`wcy0969@gmail.com`), independent researcher *(AI-collaborative release)*. Won Chul Yang conceived the research program and takes responsibility for the mathematical statements, proofs, and accompanying verification materials. Automated computational tools assisted with mathematical exploration, Lean 4 formalization, verification scripting, and manuscript preparation under author review, with the core Lean 4 kernel (`v4.35.0`, at most `[propext, Quot.sound]`) and independent exact-arithmetic replays serving as the verification gate.

## License

Code, Lean sources, and verification artifacts are licensed under Apache-2.0 (`LICENSE`). Text and manuscript files are licensed under CC BY 4.0 (`LICENSE-text`).
