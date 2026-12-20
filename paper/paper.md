# Self-Dual Code Classification of Cubic $T$-Count Floors and Measurement-Free Hadamard Seam Rigidity

**Won Chul Yang**  
Independent Researcher, Republic of Korea — `wcy0969@gmail.com`  
Dual-Rail Carrier Program — Public edition v1.0.0 (2026)  
*Synced Markdown synopsis of the authoritative full manuscript (`paper.pdf`, 48 pages).*

---

## Abstract

We study the exact $T$-count $\delta(U)$ of diagonal third-level Clifford-hierarchy gates, addressing Mazumder's open problems on floor tightness and measurement-free internal Hadamard seams. For every non-Clifford pure-cubic gate $U_f$ on $n$ qubits with stabilizer nullity $\nu$, we prove that $\delta(U_f)$ is always odd and classify every defect level $\delta(U_f) = 2\nu + 1 + 2k$ ($k \ge 0$) by an exact correspondence with binary self-dual linear codes of parameters $[2\nu + 2 + 2k, \nu + 1 + k, \ge 4]$ restricted to codimension-$k$ subspaces. At $k = 0$, the floor $\delta(U_f) = 2\nu + 1$ holds if and only if the reduced cubic form is isomorphic to the canonical quotient cubic of an indecomposable self-dual code, and every codeword $u$ of weight $w$ and support $S$ obeys the universal slice-rank identity $\operatorname{rank}_{\mathbb{F}_2} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = w - 2 \dim \widetilde{\mathcal{C}}[S]$. This correspondence certifies exact tight censuses through $n = 9$, establishes the complete exact-$T$-count and OP5-defect atlas across all $11$ nonzero orbits at $n = 7$, proves that the equal-coordinate subtracted and extended Golay codes yield tight gates with zero rank-$2$ slices at $n = 10$ and $n = 11$, and reveals that contraction-rank spectra fail to separate tight from strict gates at $n = 8$. Constructive two-step parity induction proves $\delta(U_{f_n}) = 2n + 1$ for the line cubic $f_n$ for all $n \ge 5$, while a slice-rank weight bound combined with the Griesmer bound yields an explicit field-trace family $C^{(k)}$ ($n = 3k$) with exact Griesmer sum $g(k) = 7k + 1 - s_2(k)$ and linear excess $\Delta_{\mathrm{OP5}} = \Omega(n)$. On the circuit side, wire-rank monotonicity collapses every $(h, 1)$ measurement-free clean-ancilla circuit to a one-qubit $\mathbb{Z}[\zeta_8]$ transfer chain. A constructive four-bucket parity splice and joint Gram-rank counting establish $t \ge \delta(U)$ unconditionally for all $(3, 1)$ circuits (with sharp bounds $t \ge 2\nu + 5$ and $t \ge \mathrm{floor}(U) + 4$ for rank-$2$ interference, $k = 1$) and for every ordered two-layer commuting Pauli-gadget circuit of intrinsic cross-commutation rank $s \le 1$ across arbitrary qubit counts, ancilla counts, and diagonal level-$3$ gates. For stratum $(4, 1)$, a universal quadratic-product splitting lemma, an exact nonconstant-affine switch identity, a three-affine hybrid splice, a triangle-parity obstruction, and sharp rank-$4$ joint Gram-rank bounds establish $t \ge \mathrm{floor}(U)$ unconditionally for all $(4, 1)$ circuits and $t \ge \delta(U)$ across every subcase outside the rank-$4$ degree-$4$ cancellation regime, where $t \ge \delta(U) - 2$ holds universally.

*Keywords.* $T$-count optimization, binary self-dual codes, cubic Boolean forms, Clifford hierarchy, path sums, slice rank, triorthogonal codes.  
*MSC 2020.* Primary 81P68; Secondary 11T71, 15A69, 94B05, 68V20.

---

## 1. Introduction

Fault-tolerant quantum computation in the Clifford+$T$ gate set concentrates resource cost in non-Clifford $T$ gates. For diagonal unitaries $U$ in the third level $\mathcal{C}_3$ of the Clifford hierarchy, Amy and Mosca showed that the minimum $T$-count $\delta(U)$ over Hadamard-free $\{\mathrm{CNOT}, T\}$ circuits (with diagonal Cliffords free) equals the Hamming distance from the odd-parity residue $\mathrm{Res}_2(U)$ to the punctured Reed–Muller code $\mathrm{RM}(n-4, n)^*$, matching the symmetric tensor rank of Heyfron and Campbell. Mazumder (`arXiv:2610.01024v3` and `supplement.pdf`) introduced an efficiently computable isotropy floor $\mathrm{floor}(U) = 2\nu(U) - r$ in general and $2\nu(U) + 1$ for non-Clifford pure-cubic gates ($\delta(U) \ge \mathrm{floor}(U) \ge \nu(U)$), and formulated Open Problems 4 and 5 together with the all-$n$ line-cubic conjecture.

### Table 1: Summary of Main Results

| Result | Scope | Exact Statement |
| --- | --- | --- |
| Theorem 3.1 (Oddness) | All $n \ge 3$, pure-cubic | $\delta(U_f)$ is always odd and $\Delta_{\mathrm{OP5}}(U_f) \in 2\mathbb{Z}_{\ge 0}$ |
| Theorem 3.3, Proposition 3.5 | All $\nu \ge 3$, $k \ge 0$ | $\delta(U_f) \le 2\nu + 1 + 2k \iff T_{\bar{f}} \cong \overline{T}_{\widetilde{\mathcal{C}}}\vert_{H^3}$ ($d \ge 4$ at min $k$); $\operatorname{rank} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = w - 2 \dim \widetilde{\mathcal{C}}[S]$ |
| Fact 3.4, Corollary 3.6 | $n \le 9$; $n = 10, 11$ | Complete $11$-orbit $n=7$ $\delta$-atlas; $13/13$ injective tight codes ($2m \le 20$); Golay $\mathrm{low} = 0$ tight gates |
| Theorem 4.1 (Line cubic) | All $n \ge 5$ | $\delta(U_{f_n}) = 2n + 1$ via two-step parity induction preserving $\{e_0, e_0+e_1\}$ |
| Lemma 4.2, Theorem 4.5 | All $n$ ($a \neq 0$), $k \ge 1$ | $\operatorname{wt}(Ya) \ge \operatorname{rank} T(a) + 2$; $C^{(k)}$ ($n=3k$) obeys $g(k) = 7k + 1 - s_2(k)$ and $\Delta_{\mathrm{OP5}} \ge 2\lceil(k - s_2(k))/2\rceil$ |
| Proposition 4.6 (Bridge) | All $n$, $t = 2n+1$ | Isotropic $V \iff$ triorthogonal $Y(V)$; $2$-isotropic $W \iff Y(W)^{\star 2} \subseteq \mathcal{C}_p$ |
| Theorem 5.1 (Wire rank) | All $h \ge 1$, $a, n$ | $1 = k_1 \le \dots \le k_h = \rho_G$; every $(h,1)$ collapses to $1$-qubit $\mathbb{Z}[\zeta_8]$ chain |
| Theorems 5.3, 5.5 | $(3, 1)$, all $n, a, U$ | Unconditional $\delta(\kappa) \le N_{\mathrm{ker}}$ and $t \ge \delta(U)$; sharp $t \ge 2\nu + 5$ and $t \ge \mathrm{floor} + 4$ ($k = 1$) |
| Theorems 6.3, 6.4 | $(4, 1)$, all $n, a, U$ | Unconditional Weak OP4 $t \ge \mathrm{floor}(U)$ (sharp $k = 2$ bounds); Strong OP4 except $k = 2$ ($t \ge \delta - 2$) |
| Lemma 7.1, Theorem 7.2 | Ordered $2$-layer, $s \le 1$ | Intrinsic seam rank $s = \min r(C_{\mathrm{mid}}) \le 1 \implies t \ge \delta(U)$ for arbitrary $h, a, n, U$ |
| Fact 7.4 (Ancillas) | $1$-ancilla $t_{\mathrm{anc}} \le 7$; $(3,1),(5,2),(6,2)$ | All $X$-first ($1{,}086$) and $Z$-first words obey $\delta(U_{\mathrm{anc}}) \le t_{\mathrm{anc}} - 2$; complete $1{,}040$-tensor rank-$2$ $(3,1)$ census |

---

## 2. Preliminaries

Let $\omega = e^{i\pi/4} = \zeta_8$. Every diagonal $\mathcal{C}_3$ unitary $U$ acts as $U|x\rangle = \omega^{\phi(x)}|x\rangle$ with $\phi(x) \equiv \phi_0 + \sum_{y \neq 0} \alpha_y (y \cdot x) \pmod 8$, residue $\mathrm{Res}_2(U) = (\alpha_y \bmod 2)_{y \neq 0}$, and exact Hadamard-free $T$-count $\delta(U) = \operatorname{dist}(\mathrm{Res}_2(U), \mathrm{RM}(n-4,n)^*)$. Moments $M_A(\mathcal{S}) = |\{ y \in \mathcal{S} : A \subseteq \operatorname{supp}(y) \}| \bmod 2$ ($1 \le |A| \le 3$) depend only on $U$ modulo diagonal Cliffords, giving quadratic moment matrix $Q$ (rank $r$), alternating cubic moment tensor $T$, cubic radical $R$ (dimension $d$), full moment radical $R^*$ (dimension $d^*$), and stabilizer nullity $\nu(U) = n - d^*$.

**Definition 2.1 (Pure-cubic gate, moment tensors, and radicals).** A diagonal $\mathcal{C}_3$ gate $U$ is pure-cubic if $Q(U) = 0$ and non-degenerate if $d = 0$. The OP5 tightness excess is $\Delta_{\mathrm{OP5}}(U_f) = \delta(U_f) - (2\nu(U_f) + 1) \ge 0$.

### Table 2: Principal Symbols and Invariants

| Symbol | Definition |
| --- | --- |
| $\delta(U)$ | Exact minimum Hadamard-free $\{\mathrm{CNOT}, T\}$ $T$-count of diagonal $U \in \mathcal{C}_3$ |
| $M_A(U)$, $Q$, $T$ | Order-$\vert A\vert$ mod-$2$ moments ($1 \le \vert A\vert \le 3$), quadratic matrix $Q$, cubic tensor $T$ |
| $R$, $R^*$, $d$, $d^*$ | Cubic radical $R$ ($\dim d$) and full moment radical $R^*$ ($\dim d^*$) |
| $\nu(U)$, $\mathrm{floor}(U)$ | Stabilizer nullity $\nu = n - d^*$; isotropy floor $2\nu - r$ (general) or $2\nu + 1$ (pure-cubic) |
| $\Delta_{\mathrm{OP5}}(U_f)$ | Tightness excess $\delta(U_f) - (2\nu(U_f) + 1) \in 2\mathbb{Z}_{\ge 0}$ for non-Clifford pure-cubic $U_f$ |
| $N_{2r}(f)$, $\mathrm{low}(f)$ | Counts of nonzero $a \in \mathbb{F}_2^n$ with $\operatorname{rank}_{\mathbb{F}_2} T(a) = 2r$ and $\operatorname{rank}_{\mathbb{F}_2} T(a) \le 2$ |
| $\mathrm{qw}_{\mathrm{lin}}(f)$, $\alpha_3$, $\alpha_2$ | Linear quadratization width $n - \alpha_3$; max dims of $3$-isotropic $V$ and $2$-isotropic $W$ |
| $\overline{T}_{\widetilde{\mathcal{C}}}$ | Canonical quotient cubic $3$-form on $\widetilde{\mathcal{C}} / \langle \mathbf{1}_{2m} \rangle$ for $[2m, m]$ self-dual code $\widetilde{\mathcal{C}}$ |
| $(h, \rho_G)$, $V$, $N_{\mathrm{ker}}$, $\kappa$ | Internal Hadamard count $h$, output rank $\rho_G$, fiber kernel $V$, kernel-meeting count $N_{\mathrm{ker}}$, correction $\kappa$ |
| $\vec{\Gamma}$, $s(A, B)$, $r(C_{\mathrm{mid}})$ | Ordered anticommutation DAG, intrinsic cross-commutation rank, and middle-Clifford Hadamard rank |

---

## 3. Self-Dual Code Classification of Tight Pure-Cubic Gates

**Theorem 3.1 (Universal oddness).** For every non-Clifford pure-cubic gate $U_f$ on $n \ge 3$ qubits, $\delta(U_f)$ is odd, and $\Delta_{\mathrm{OP5}}(U_f) = \delta(U_f) - (2\nu(U_f) + 1) \in 2\mathbb{Z}_{\ge 0}$.

*Proof.* Translating any even-size parity set $\mathcal{S} = \{y_1, \dots, y_{2k}\}$ by $v = y_1$ drops $y_1 \oplus y_1 = 0$ and preserves all order-$\le 3$ moments modulo $2$ because $M_1(\mathcal{S}) = 0$, $M_2(\mathcal{S}) = 0$, and $2k \equiv 0 \pmod 2$. Thus no minimum parity set has even size. $\square$

**Lemma 3.2 (Canonical quotient cubic of a self-dual code).** For every binary $[2m, m]$ self-dual code $\widetilde{\mathcal{C}} \subseteq \mathbb{F}_2^{2m}$ ($m \ge 1$), the form $T_{\widetilde{\mathcal{C}}}(u,v,w) = \sum_{j=1}^{2m} u_j v_j w_j \bmod 2$ is alternating with $\mathbf{1}_{2m}$ in its radical, descending canonically (and independently of puncture coordinate $p$) to $\overline{T}_{\widetilde{\mathcal{C}}} \in \Lambda^3((\widetilde{\mathcal{C}}/\langle \mathbf{1}_{2m} \rangle)^*)$ on $\mathbb{F}_2^{m-1}$. Moreover, $\overline{T}_{\widetilde{\mathcal{C}}}$ is non-degenerate if and only if $\widetilde{\mathcal{C}}$ is indecomposable (which forces $d(\widetilde{\mathcal{C}}) \ge 4$ for $m \ge 2$).

*Proof.* Self-duality gives $T_{\widetilde{\mathcal{C}}}(u,u,v) = \langle u, v \rangle = 0$ and $T_{\widetilde{\mathcal{C}}}(\mathbf{1}_{2m}, u, v) = \langle u, v \rangle = 0$. The shortened subcode $\mathcal{C}_p = \{u \in \widetilde{\mathcal{C}} : u_p = 0\}$ maps isomorphically to $\widetilde{\mathcal{C}}/\langle \mathbf{1}_{2m} \rangle$ with $u_p v_p w_p = 0$. At $m = 1$, $\{00, 11\}$ is indecomposable on $\mathbb{F}_2^0$. For $m \ge 2$, a nonzero coset $[u]$ lies in the radical iff $u \star v \in \widetilde{\mathcal{C}}$ for all $v \in \widetilde{\mathcal{C}}$, which splits $\widetilde{\mathcal{C}}$ along $\operatorname{supp}(u)$ and its complement into a direct sum of self-dual subcodes (and any weight-$2$ codeword yields such a splitting, forcing $d \ge 4$ when indecomposable). $\square$

**Theorem 3.3 (Grand self-dual code embedding).** Let $U_f$ be non-Clifford pure-cubic with stabilizer nullity $\nu = n - d \ge 3$ and reduced cubic tensor $T_{\bar{f}}$. (1) For every $k \ge 0$, $\delta(U_f) \le 2\nu + 1 + 2k$ holds iff $T_{\bar{f}} \cong \overline{T}_{\widetilde{\mathcal{C}}}\vert_{H^3}$ for a $[2\nu + 2 + 2k, \nu + 1 + k]$ self-dual code $\widetilde{\mathcal{C}}$ and codimension-$k$ subspace $H \le \widetilde{\mathcal{C}}/\langle \mathbf{1} \rangle$. (2) At the exact minimum $k = \Delta_{\mathrm{OP5}}(U_f)/2$, every realizing self-dual code automatically satisfies $d(\widetilde{\mathcal{C}}) \ge 4$. (3) At $k = 0$, $\delta(U_f) = 2\nu + 1$ holds iff $T_{\bar{f}} \cong \overline{T}_{\widetilde{\mathcal{C}}}$ for an indecomposable $[2\nu + 2, \nu + 1, \ge 4]$ self-dual code.

*Proof.* Reduce to $d = 0, \nu = n$. Puncturing the preimage of $H$ in $\mathcal{C}_p$ gives a parity matrix of length $2n + 1 + 2k$. Conversely, given a minimal parity matrix $Y$ of odd length $2n + 1 + 2k'$ ($k' \le k$), appending $2(k-k')+1$ zero rows produces a self-orthogonal $(n+1)$-space $\mathcal{D} = \operatorname{im}(\widetilde{Y}) \oplus \langle \mathbf{1} \rangle$ whose symplectic quotient $W = \mathcal{D}^\perp / \mathcal{D}$ of dimension $2k$ admits a $k$-dimensional Lagrangian $L$ lifting via $\pi_W$ to a $[2n+2+2k, n+1+k]$ self-dual code $\widetilde{\mathcal{C}}$. For any realizing $\widetilde{\mathcal{C}}$ at minimal $k = \Delta_{\mathrm{OP5}}/2$, minimality of $\delta(U_f)$ forces all $2m$ rows of the augmented basis matrix $\widetilde{Y}$ of $H_p$ to be pairwise distinct, ruling out odd-weight and weight-$2$ vectors in $\mathcal{D}^\perp \supseteq \widetilde{\mathcal{C}}$ where $\mathcal{D} = H_p \oplus \langle \mathbf{1}_{2m} \rangle$. At $k = 0$, Lemma 3.2 forces indecomposability and $d \ge 4$. $\square$

**Fact 3.4 (Self-dual tight census ($n \le 9$) and complete $n = 7$ orbit atlas).** Exact Pless-mass-certified enumeration across $2m \in \{8, 10, 12, 14, 16, 18, 20\}$ yields $1, 0, 1, 1, 2, 2, 6$ indecomposable $[2m, m, \ge 4]$ self-dual codes ($13$ total), all $13$ producing pairwise distinct cubic orbits (injectivity of $\Phi$ for $2m \le 20$). On $n = 7$, all $11$ nonzero $\mathrm{GL}_7(\mathbb{F}_2)$-orbits sum to $34{,}359{,}738{,}367 = 2^{35} - 1$ ($5$ tight, $6$ strict), with unique $\mathrm{qw}_{\mathrm{lin}} = 3$ orbit $O_{7.10}$ ($G_2(2)$ octonion $3$-form, $\delta = 19$). On $n = 9$, Pless code $j_{20} = (d_4^5)^+$ yields a new non-forest, non-line, non-factorizable tight gate ($\delta = 19, \mathrm{low} = 5, \alpha_2 = 4$).

### Table 3: Complete Exact $\mathrm{GL}_7(\mathbb{F}_2)$-Orbit Atlas ($n = 7$)

| Orbit | Class | Size | $d$ | $\nu$ | $2\nu+1$ | $\mathrm{fl}_{\mathrm{MW}}$ | $\delta$ | $\Delta_{\mathrm{OP5}}$ | $\mathrm{low}$ | $\mathrm{qw}_{\mathrm{lin}}$ | $\alpha_2(\#)$ | Witness code |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $O_{7.1}$ | CCZ ($d=4$) | 11,811 | 4 | 3 | 7 | 7 | 7 | 0 | 127 | 1 | 5(7) | $e_8$ |
| $O_{7.2}$ | factor_sp6 | 1,763,776 | 0 | 7 | 15 | 15 | 15 | 0 | 63 | 1 | 3(135) | $d_{16}^+$ |
| $O_{7.3}$ | $W_1$ ($d=2$) | 2,314,956 | 2 | 5 | 11 | 11 | 11 | 0 | 63 | 1 | 4(15) | $d_{12}$ |
| $O_{7.4}$ | $\mathbb{F}_4$ ($d=1$) | 21,165,312 | 1 | 6 | 13 | 17 | 17 | 4 | 1 | 2 | 3(21) | $h_{18}$ (codim 2) |
| $O_{7.5}$ | $D_2$ ($d=1$) | 45,354,240 | 1 | 6 | 13 | 13 | 13 | 0 | 29 | 2 | 3(49) | $(e_7^2)^+$ |
| $O_{7.6}$ | Triangle ($d=1$) | 59,527,440 | 1 | 6 | 13 | 15 | 15 | 2 | 15 | 2 | 4(1) | $f_{16}$ (codim 1) |
| $O_{7.7}$ | $G_2$-Fano | 238,109,760 | 0 | 7 | 15 | 17 | 19 | 4 | 7 | 2 | 3(15) | $c_{20,3}$ (codim 2) |
| $O_{7.8}$ | $\mathbb{F}_4$-ext | 444,471,552 | 0 | 7 | 15 | 17 | 19 | 4 | 1 | 2 | 3(5) | $c_{20,6}$ (codim 2) |
| $O_{7.9}$ | Line $f_7$ | 2,222,357,760 | 0 | 7 | 15 | 15 | 15 | 0 | 13 | 2 | 3(9) | $f_{16}$ |
| $O_{7.10}$ | $G_2(2)$ octonion | 13,545,799,680 | 0 | 7 | 15 | 19 | 19 | 4 | 0 | 3 | 2(63) | $c_{20,5}$ (codim 2) |
| $O_{7.11}$ | $D_2$-ext$_2$ | 17,778,862,080 | 0 | 7 | 15 | 17 | 17 | 2 | 3 | 2 | 3(1) | $h_{18}$ (codim 1) |

### Table 4: Indecomposable Self-Dual Codes ($2m = 8, \dots, 20$) and Golay Tight Gates ($n = 10, 11$)

| $n$ | $2m$ | Code | Tight Cubic Representative | $\delta$ | $\mathrm{low}$ | Contraction Rank Spectrum |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 8 | $e_8$ | $x_0 x_1 x_2$ (CCZ) | 7 | 7 | $\{2:7\}$ |
| 5 | 12 | $d_{12}$ | $x_0(x_1 x_4 + x_2 x_3)$ | 11 | 15 | $\{2:15,\; 4:16\}$ |
| 6 | 14 | $(e_7^2)^+$ | $x_0 x_4 x_5 + x_1 x_2 x_3$ ($D_2$) | 13 | 14 | $\{2:14,\; 4:49\}$ |
| 7 | 16 | $d_{16}^+$ | $x_0(x_1 x_2 + x_3 x_4 + x_5 x_6)$ | 15 | 63 | $\{2:63,\; 6:64\}$ |
| 7 | 16 | $f_{16}$ | $f_7 = \sum_{i=0}^4 x_i x_{i+1} x_{i+2}$ | 15 | 13 | $\{2:13,\; 4:82,\; 6:32\}$ |
| 8 | 18 | $h_{18}$ | $f_8 = \sum_{i=0}^5 x_i x_{i+1} x_{i+2}$ | 17 | 9 | $\{2:9,\; 4:102,\; 6:144\}$ |
| 8 | 18 | $i_{18,1}$ | $x_0(x_1 x_2 + x_3 x_4) + x_5 x_6 x_7$ | 17 | 22 | $\{2:22,\; 4:121,\; 6:112\}$ |
| 9 | 20 | $d_{20}^+$ | $x_0(x_1 x_2 + x_3 x_4 + x_5 x_6 + x_7 x_8)$ | 19 | 255 | $\{2:255,\; 8:256\}$ |
| 9 | 20 | $c_{20,2}$ | $D_3 = x_0 x_1 x_2 + x_3 x_4 x_5 + x_6 x_7 x_8$ | 19 | 21 | $\{2:21,\; 4:147,\; 6:343\}$ |
| 9 | 20 | $c_{20,3}$ | $x_0(x_1 x_2 + x_3 x_4 + x_5 x_6) + x_6 x_7 x_8$ | 19 | 37 | $\{2:37,\; 4:218,\; 6:128,\; 8:128\}$ |
| 9 | 20 | $c_{20,4}$ | $x_0 x_1 x_2 + x_2 x_3 x_4 + x_4 x_5 x_6 + x_6 x_7 x_8$ | 19 | 15 | $\{2:15,\; 4:144,\; 6:288,\; 8:64\}$ |
| 9 | 20 | $c_{20,5}$ | $f_9 \cong x_0 x_1 x_2 + x_0 x_3 x_4 + x_1 x_5 x_6 + x_2 x_7 x_8$ | 19 | 9 | $\{2:9,\; 4:111,\; 6:327,\; 8:64\}$ |
| 9 | 20 | $c_{20,6}$ | Pless $j_{20} = (d_4^5)^+$ pentagonal cubic | 19 | 5 | $\{2:5,\; 4:90,\; 6:320,\; 8:96\}$ |
| 10 | 22 | $g_{22}$ | Equal-coord. subtracted Golay $\overline{T}_{g_{22}}$ | 21 | 0 | $\{4:77,\; 6:330,\; 8:616\}$ |
| 11 | 24 | $\mathcal{G}_{24}$ | Extended Golay cubic $\overline{T}_{\mathcal{G}_{24}}$ | 23 | 0 | $\{6:759,\; 10:1288\}$ |

**Proposition 3.5 (Universal self-dual slice-rank formula).** For every $[2m, m]$ binary self-dual code $\widetilde{\mathcal{C}}$ and every codeword $u \in \widetilde{\mathcal{C}}$ of support $S = \operatorname{supp}(u)$ and weight $w = |S|$, setting $\widetilde{\mathcal{C}}[S] = \{c \in \widetilde{\mathcal{C}} : \operatorname{supp}(c) \subseteq S\}$, we have $\operatorname{rank}_{\mathbb{F}_2} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = w - 2 \dim_{\mathbb{F}_2} \widetilde{\mathcal{C}}[S]$. In particular, whenever $0 < w < 2 d(\widetilde{\mathcal{C}})$, $\widetilde{\mathcal{C}}[S] = \{0, u\}$ and $\operatorname{rank}_{\mathbb{F}_2} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = w - 2$.

*Proof.* Letting $V = \operatorname{im}(\rho_S : \widetilde{\mathcal{C}} \to \mathbb{F}_2^S)$, self-duality gives $V^\perp = \widetilde{\mathcal{C}}[S]\vert_S \subseteq V$, so $\operatorname{rank} = \dim V - \dim V^\perp = w - 2 \dim \widetilde{\mathcal{C}}[S]$. When $0 < w < 2 d(\widetilde{\mathcal{C}})$, no proper nonzero sub-support codeword exists inside $S$, giving $\dim \widetilde{\mathcal{C}}[S] = 1$. $\square$

**Corollary 3.6 (Golay tight gates with zero rank-$2$ slices).** The equal-coordinate subtracted Golay code $g_{22}$ ($[22, 11, 6]$) and extended Golay code $\mathcal{G}_{24}$ ($[24, 12, 8]$) define non-degenerate tight pure-cubic gates on $n = 10$ ($\delta = 21$) and $n = 11$ ($\delta = 23$) with $\mathrm{low}(f) = 0$, saturating $\operatorname{rank}_{\mathbb{F}_2} \overline{T}_{\widetilde{\mathcal{C}}}([u]) = \min(\operatorname{wt}(u), 2m - \operatorname{wt}(u)) - 2$ on all $1{,}023$ and $2{,}047$ nonzero cosets.

*Proof.* Neither code decomposes by minimum-distance constraints, giving exact tightness via Lemma 3.2 and Theorem 3.3. Every minimal coset weight satisfies $w \in \{6, 8, 10\} < 12 = 2d$ in $g_{22}$ and $w \in \{8, 12\} < 16 = 2d$ in $\mathcal{G}_{24}$, so Proposition 3.5 gives rank $w - 2 \ge 4$ uniformly across every nonzero coset. $\square$

---

## 4. Line Cubics, Slice-Rank Weight Obstructions, and Triorthogonal Subcodes

**Theorem 4.1 (All-$n$ tightness of the line cubic).** For every $n \ge 3$, the line cubic $f_n = \sum_{i=0}^{n-3} x_i x_{i+1} x_{i+2}$ satisfies $\delta(U_{f_n}) = 2\nu(U_{f_n}) + 1$, with $\nu(U_{f_4}) = 3$ ($\delta = 7$) and $\nu(U_{f_n}) = n$ ($\delta = 2n + 1$) for $n = 3$ and all $n \ge 5$.

*Proof.* Non-degeneracy for $n \ge 5$ follows from $T_{f_n}(w, e_i, e_{i+2}) = w_{i+1} = 0$ and the two endpoint contractions. Two-step induction preserves $\{e_0, e_0 \oplus e_1\} \subseteq \mathcal{S}_n$ with base cases $n = 3$ ($\mathcal{S}_3 = \mathbb{F}_2^3 \setminus \{0\}$) and $n = 6$ (disjoint union of two CCZ sets translated by $e_3$). From $n - 2$ to $n$, $\mathcal{S}' = \mathcal{S}_{n-2} \triangle \mathcal{S}_{\mathrm{CCZ}}(e_0 \oplus e_3, e_1, e_2)$ cancels $e_2$ to give even size $2n + 2$, and translating by $e_2 \oplus e_3$ yields $|\mathcal{S}_n| = 2n + 1$ preserving $\{e_0, e_0 \oplus e_1\}$. $\square$

**Lemma 4.2 (Slice-rank weight lemma).** For any non-degenerate pure-cubic gate $U_f$ on $n$ qubits and any parity representation $Y \in \mathbb{F}_2^{t \times n}$ with column code $\mathcal{C} = \operatorname{im}(Y)$, every $a \neq 0$ obeys $\operatorname{wt}(Ya) \ge \operatorname{rank}_{\mathbb{F}_2} T(a) + 2 \ge 4$, hence $d(\mathcal{C}) \ge r_{\min}(f) + 2$ and $\sum_{j=2}^r A_{2j}(\mathcal{C}) \le \sum_{j=1}^{r-1} N_{2j}(f)$.

*Proof.* On $S = \operatorname{supp}(Ya)$ of even size $w$, every column restriction lies in $E_w$ whose inner product has radical $\langle \mathbf{1}_S \rangle$ and rank $w - 2$, bounding $\operatorname{rank} T(a) \le w - 2$. $\square$

**Proposition 4.3 (Mod-$4$ parity dichotomy and closed-form $n = 6, 7$ obstructions).** Every self-orthogonal $[t, n]$ code obeys $\sum_k A_{4k} \in \{2^n, 2^{n-1}\}$. At $(n, t) = (6, 13)$ with $d \ge 4$, $A_4 = 10 + 5 A_{12} \ge 10$; at $(n, t) = (7, 15)$ with $d \ge 4$, $A_4 = 3 A_{12} + 14 A_{14} \ge 9$.

*Proof.* Weight modulo $4$ is additive on self-orthogonal codes. Solving the MacWilliams system $B_s = A_s$ for $s \in \{0, 2, 4, 6\}$ gives the two formulas, and nonnegativity plus the Mod-$4$ dichotomy forces $A_4 \ge 10$ and $A_4 \ge 9$. $\square$

**Fact 4.4 (Power and spectral insufficiency of $\mathrm{fl}_{\mathrm{MW}}$).** Exact rational LP yields $\mathrm{fl}_{\mathrm{MW}} = \delta$ on $9/9$ orbits for $n \le 6$ and $9/11$ at $n = 7$. At $n = 8$, $W_{\mathrm{cross,ext}} = x_0 x_1 x_2 + x_0 x_3 x_4 + x_1 x_5 x_6 + x_3 x_5 x_7$ matches the full contraction-rank spectrum $\{2:9, 4:102, 6:144\}$ and $\mathrm{fl}_{\mathrm{MW}} = 17$ of $f_8$, yet obeys $\delta \ge 19$.

**Theorem 4.5 (Infinite $\Omega(n)$ strict-defect family with exact digit-sum bound).** For $C^{(k)}(X, Y, Z) = \operatorname{Tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(XYZ)$ on $n = 3k$ qubits ($k \ge 1$), every nonzero vector has contraction rank $2k$, the Griesmer sum evaluates to $g(k) = 7k + 1 - s_2(k)$ (where $s_2(k)$ is the binary digit sum of $k$), and $\delta(U_{C^{(k)}}) \ge \mathrm{odd}(7k + 1 - s_2(k))$, yielding $\Delta_{\mathrm{OP5}}(U_{C^{(k)}}) \ge 2\lceil (k - s_2(k))/2 \rceil \ge k - s_2(k) = \Omega(n)$.

*Proof.* Non-degeneracy of the trace gives $\ker T(v) = \mathbb{F}_{2^k} \cdot v$ of dimension $k$, hence $d(\mathcal{C}) \ge 2k + 2$ by Lemma 4.2. Applying the Griesmer bound, $\lceil(2k+2)/2^i\rceil = 1 + \lfloor(2k+1)/2^i\rfloor$, Legendre's identity $\sum_{i \ge 0} \lfloor m/2^i \rfloor = 2m - s_2(m)$, and Theorem 3.1 gives $g(k) = 7k + 1 - s_2(k)$ and the stated excess bound. $\square$

**Proposition 4.6 (Triorthogonal subcodes and sharpened Schur-square dictionary).** For any parity representation $Y$ of non-degenerate pure-cubic $U_f$ with column code $\mathcal{C} = \operatorname{im}(Y)$: (1) $T_f\vert_{V^3} = 0 \iff Y(V) \le \mathcal{C}$ is triorthogonal; (2) $T_f(W, W, \mathbb{F}_2^n) = 0 \iff Y(W)^{\star 2} \subseteq \mathcal{C}^\perp$; (3) at $t = 2n + 1$, $T_f(W, W, \mathbb{F}_2^n) = 0 \iff Y(W)^{\star 2} \subseteq \mathcal{C}$ strictly, so distinct weight-$4$ words in $Y(W)$ are pairwise disjoint.

*Proof.* Triple overlap equals $\langle (Yu) \star (Yv), Yw \rangle$, giving (1) and (2). At $t = 2n + 1$, $\mathcal{C}^\perp = \mathcal{C} \oplus \langle \mathbf{1}_t \rangle$ while $(Yu) \star (Yv)$ has even weight $\langle Yu, Yv \rangle = 0$ and $\mathbf{1}_t$ has odd weight, forcing strict containment in $\mathcal{C}$. $\square$

---

## 5. Wire-Rank Monotonicity and Unconditional Resolution of Stratum $(3, 1)$

**Theorem 5.1 (Universal wire-rank monotonicity and $(h, 1)$ collapse).** Across internal Hadamards $1, \dots, h$, wire ranks satisfy $1 = k_1 \le k_2 \le \dots \le k_h = \rho_G$ with $k_{j+1} \in \{k_j, k_j + 1\}$. Every $(h, 1)$ circuit collapses to the one-qubit $\mathbb{Z}[\zeta_8]$ transfer chain $M(x) = H Z(\theta_{h-1}(x)) H \cdots H Z(\theta_1(x)) H |0\rangle = \omega^{\gamma(x)}|b(x)\rangle$ with $b(x)$ affine, $\theta_j(x) \bmod 2$ constant, and $(\theta_j(x)/2) \bmod 2$ affine when $\theta_j$ is even.

*Proof.* Each Hadamard overwrites one row (dropping rank by at most $1$) and introduces a new unit column ($+1$). At $\rho_G = 1$, every $k_j = 1$, forcing $H_{j+1}$ to overwrite the sole wire carrying $w_j$. $\square$

**Lemma 5.2 ($\mathbb{Q}(\omega)$-rigidity and $(3, 1)$ transfer solutions).** On $(2m+1, m)$, $\sum_{v \in V} \omega^{R_x(v)} = 2^m \sqrt{2} \omega^{\phi(x)}$ forces $R_x(v) \equiv \phi(x) + 1 - 2 b_x(v) \pmod 8$ for balanced $b_x$. At $(3, 1)$, all $4$ solutions satisfy $\theta_1 \equiv 2 + 4g$, $\theta_2 \equiv 2 + 4(g \oplus b)$, $\gamma \equiv 1 - 2g \pmod 8$, with Dickson rank $2k \in \{0, 2\}$.

*Proof.* Expanding in the $\mathbb{Q}$-basis $\{1, \sqrt{2}, i, i\sqrt{2}\}$ forces $a_1 = a_7 = 2^m$ and all other multiplicities zero. Dickson's expansion modulo $8$ rules out $k \ge 2$ for $U \in \mathcal{C}_3$. $\square$

**Theorem 5.3 (Sharp quotient-radical bound at $(3, 1)$).** When $k = 1$, every $(3, 1)$ circuit satisfies $t \ge 2\nu(U) + 5$ for non-Clifford pure-cubic $U$ ($t \ge 2\nu(U) + 6$ if $t_0$ is even) and $t \ge \mathrm{floor}(U) + 4$ for general diagonal $U \in \mathcal{C}_3$. Sharpness is attained by Witness B ($n = 3, a = 1, t = 11$ for CCZ).

*Proof.* Collecting all kernel-free odd parities into $S_0$, quotienting the isotropic blocks $I_2, I_3$ by $I_j \cap \langle \mathbf{1} \rangle$ merges all $Q_{01}$-scalar contributions into a single linear constraint $\lambda$ on the full moment slice $\mathcal{M}_U(w)$, while the joint Gram-rank map $F(x) = (Y_0 x, x_0, x_1)$ gives $2\dim Y_0(W_0) \le t_0 + r - 2$, bounding $\nu(U)$ by $(t - 5)/2$ (pure-cubic, odd $t_0$), $(t - 6)/2$ (pure-cubic, even $t_0$), and $(t + r - 4)/2$ (general). $\square$

**Lemma 5.4 (Constructive bucket-splice lemma).** For any two even-size multisets $S_2, S_3$ with $M_1 = 0$ and $Q = Q_{01}$ and any $\Delta_{\mathrm{target}}$ with $(\Delta_{\mathrm{target}})_0 = (\Delta_{\mathrm{target}})_1 = 0$, there exists an explicit multiset $S_{\mathrm{final}}$ of size at most $|S_2| + |S_3|$ satisfying $M_1 = 0$, $Q = Q_{01}$, and $T(S_{\mathrm{final}}) = T(S_2) \oplus T(S_3) \oplus (\Delta_{\mathrm{target}} \wedge Q_{01})$.

*Proof.* All four $(x_0, x_1)$-buckets of $S_2$ and $S_3$ have odd size, hence are nonempty. Picking $r_2 \in B_{00}(S_2)$, $y_2 \in B_{10}(S_2)$, $y_3 \in B_{01}(S_3)$, setting $v = (y_2 \oplus r_2) \oplus e_0$, $w = v \oplus (y_3 \oplus e_1)$, forming $\widehat{S} = (S_2^{\oplus r_2} \setminus \{\mathbf{0}, e_0 \oplus v\}) \sqcup (S_3^{\oplus w} \setminus \{e_1 \oplus v\}) \sqcup \{v, e_0 \oplus e_1 \oplus v, \mathbf{0}\}$ (adding the $4$-element plane $K_v$ mod $2$), and translating by $\Delta = \Delta_{\mathrm{target}} \oplus r_2 \oplus y_3 \oplus e_1$ matches all moments in size at most $|S_2| + |S_3|$. $\square$

**Theorem 5.5 (Unconditional Strong OP4 and Supplement OP3 at $(3, 1)$).** For every $n \ge 1, a \ge 0$, every diagonal $U \in \mathcal{C}_3$, and every $(3, 1)$ circuit, $\delta(\kappa) \le N_{\mathrm{ker}}$ and $t \ge \delta(U)$ hold unconditionally.

*Proof.* Immediate for $k = 0$ (Clifford $-2g$), and by Lemma 5.4 for $k = 1$. $\square$

---

## 6. Complete All-$n$ Classification of Stratum $(4, 1)$

**Proposition 6.1 ($(4, 1)$ classification and Affine XOR-Shift).** At $(4, 1)$, all $56$ transfer-matrix solutions (out of $512$) split into parity patterns $(0, 1, 0)$ ($16$), $(1, 0, 1)$ ($16$), and $(0, 0, 0)$ ($24$). Block substitution $P(x, 0) + \ell(x)\theta(x) \equiv P(x, \ell(x)) \pmod 8$ closes Strong OP4 unconditionally for patterns $(0, 1, 0)$ and $(1, 0, 1)$.

*Proof.* Direct evaluation of $8^3$ triples classifies all $56$ solutions; mod-$2$ degree in $\mathcal{C}_3$ forces $g_1$ or $g_2$ affine in patterns $(0,1,0)$ and $(1,0,1)$, allowing direct block substitution with zero extra $T$-gates. $\square$

**Lemma 6.2 (Universal quadratic-product splitting lemma).** For all $n \ge 1$ and $g_1, g_2 \in \mathrm{RM}(2, n)$ with homogeneous parts $q_1, q_2$, $\deg(g_1 g_2) \le 3 \iff q_1 \wedge q_2 = 0$, in which case there exist affine $\ell_1, \ell_2$ with $g_1 g_2 \equiv \ell_1 g_1 \oplus \ell_2 g_2 \pmod{\mathrm{RM}(2, n)}$.

*Proof.* Put $q_1$ in Dickson normal form of rank $2k$ and construct $\lambda$ explicitly for $k = 0, 1, 2$, and $k \ge 3$ ($q_2 \in \{0, q_1\}$). $\square$

**Theorem 6.3 (Strong OP4 for $(4, 1)$ Cases 1, 2 ($a_i \in \{0, x_0\}$ or $k \le 1$) and Case 3).** Strong OP4 ($t \ge \delta(U)$) and $\delta(\kappa) \le N_{\mathrm{ker}}$ hold unconditionally across all $n, a, U$ for Case 1 ($a_2 \in \{0, x_0\}$ or $a_2 = 1, k \le 1$), Case 2 ($a_1 = x_0$ or $a_1 = 1, k \le 1$), and Case 3 (hybrid switch). In Case 1 with $a_2 = 0$ and affine $c_2$, $t \ge 2\nu(U) + 2$ holds for every non-Clifford pure-cubic gate at arbitrary rank $2k \ge 2$ and is sharp (Witness A: $n = 5, t = 12$).

*Proof.* Lemma 6.2 and Lemma 5.4 close Case 1/2 ($a_i = 0$ or $a_i = 1, k \le 1$). For nonconstant $a_i = x$, writing $g = \ell \oplus xm$, $L = \ell \oplus m$, $c = xh \oplus mj \oplus c_0$ gives $(2x + 4c)g \equiv (2x + 4c)L + 4g(j \oplus c_0) + \mathrm{Clifford} \pmod 8$ directly. In Case 3, substituting $(w_1, w_2, w_3) = (0, \alpha_1, \alpha_2)$ matches $\gamma$ up to the Clifford residual $4\alpha_2(\alpha_1 \oplus b) \pmod 8$. $\square$

**Theorem 6.4 ($K_3$-parity obstruction and closure of $k = 2$ at $(4, 1)$).** In Case 1 ($a_2 = 1$) and Case 2 ($a_1 = 1$), (1) triangle parity on $c_i \oplus c_j = 1$ forces $k \in \{0, 1, 2\}$ for all $n$; (2) at $k = 2$, $q_c$ falls into two $\mathrm{GL}_4$-orbits (Pfaffian $0$ and Pfaffian $1$); (3) joint Gram-rank bounds give sharp inequalities $t \ge 2\nu + 7$ ($+8$ even $t_0$) / $\mathrm{floor} + 6$ (Pfaffian $0$) and $t \ge 2\nu + 11$ ($+12$ even $t_0$) / $\mathrm{floor} + 10$ (Pfaffian $1$) (attained at $n = 6$ by $t = 19, 16, 23, 18$), proving Weak OP4 for every $(4, 1)$ circuit; (4) three-translation rank-$4$ splicing with $K_6^\sigma$ gives $\delta(\kappa) \le N_{\mathrm{ker}} + 2$ ($t \ge \delta(U) - 2$) universally.

*Proof.* Summing $c_i \oplus c_j = 1$ over $\{1, 2, 3\}$ gives $0 = 1$ in $\mathbb{F}_2$, eliminating $k \ge 3$. At $k = 2$, Pfaffian orbit classification, the joint Gram-rank map $F(x) = (Y_0 x, J_D x)$ ($B + d_D = 18$ for $\mathrm{Pf} = 0$, $22$ for $\mathrm{Pf} = 1$), and three-translation $K_6^\sigma$ splicing establish (2)–(4). $\square$

### Table 5: Complete All-$n$ Classification of Stratum $(4, 1)$

| Stratum $(4, 1)$ Class | Pointwise | Degree / Rank Constraint | Exact All-$n$ Bound |
| --- | --- | --- | --- |
| Parity $(0, 1, 0)$ | 16 | $g_1$ affine | Strong OP4 ($t \ge \delta(U)$, Prop. 6.1) |
| Parity $(1, 0, 1)$ | 16 | $g_2$ affine | Strong OP4 ($t \ge \delta(U)$, Prop. 6.1) |
| Case 1 ($a_1 = a_2 = 0$) | 8 | $q_1 \wedge q_2 = 0$, arbitrary $k$ | Strong OP4 ($t \ge \delta(U)$; sharp $t \ge 2\nu+2$ for pure-cubic, affine $c_2$, $k \ge 1$, Thm. 6.3) |
| Case 1/2 ($a_i$ nonconst., or $a_i = 1, k \le 1$) | 16 (+8 at 0) | $k \le 1$, $q_1 \wedge q_2 = 0$ | Strong OP4 ($t \ge \delta(U)$, Lem. 5.4 + Thm. 6.3) |
| Case 3 ($a_1 = x_0, a_2 = 1 \oplus x_0$) | (mix of 16) | $(1 \oplus x_0)c_1, x_0 c_2 \in \mathrm{RM}(2)$ | Strong OP4 ($t \ge \delta(U)$, $(0, \alpha_1, \alpha_2)$ splice, Thm. 6.3) |
| Case 1/2 ($a_i = 1, k = 2$) | (in 16) | $k \ge 3$ impossible ($K_3$-parity) | Sharp Weak OP4 ($t \ge \mathrm{floor} + 6 / 10$, pure-cubic $2\nu + 7 / 11$); $t \ge \delta(U) - 2$ (Thm. 6.4) |

---

## 7. Ordered Bipartite Commutation Seams and Exhaustive Ancilla Strata

**Lemma 7.1 (Intrinsic cross-commutation rank).** Let $A, B \le \mathbb{F}_2^{2q}$ be the isotropic subspaces spanned by two ordered commuting Pauli-gadget layers of $W$. Then $s(A, B) := \operatorname{rank}_{\mathbb{F}_2}(\langle a, b \rangle_{\mathrm{symp}})$ is Clifford-invariant and equals $\min r(C_{\mathrm{mid}})$ over all two-layer Clifford factorizations $W = C_2 D_2 C_{\mathrm{mid}} D_1 C_0$ whose frames diagonalize the fixed ordered presentation $(A, B)$.

*Proof.* Conjugating layer 1 to $Z^q$ and layer 2 to $C_{\mathrm{mid}}^{-1}(Z^q)$ maps the cross-pairing onto $R_A B_{\mathrm{mid}} R_B^\top$, bounding $s(A, B) \le \operatorname{rank}(B_{\mathrm{mid}}) = r(C_{\mathrm{mid}})$. Conversely, decomposing $A = K_A \oplus A_0$ and $B = K_B \oplus B_0$ into $s$ hyperbolic pairs plus an isotropic complement $K_A + K_B$ extending to a Lagrangian $L_0$ achieves $r(C_{\mathrm{mid}}) = s$. $\square$

**Theorem 7.2 (Grand rank-$1$ ordered bipartite seam theorem).** Every measurement-free circuit $W$ implementing diagonal $U \in \mathcal{C}_3$ on $|x, 0^a\rangle$ that admits two ordered commuting Pauli-gadget layers of intrinsic cross-commutation rank $s(A, B) \le 1$ (equivalently $W = C_2 D_2 C_{\mathrm{mid}} D_1 C_0$ with $r(C_{\mathrm{mid}}) \le 1$, arbitrary $h, a, n$) obeys $t = t_1 + t_2 \ge \delta(U)$ unconditionally.

*Proof.* Lemma 7.1 and Bruhat reduction reduce $C_{\mathrm{mid}}$ to $H^{(r)}$ (or identity). Cases A ($e_r \notin V_0$) and B1 ($e_r \in V_0, e_r \notin V_2$) yield direct pointwise phase equality. In Case B2 ($e_r \in V_0 \cap V_2$), Pauli phase-difference linearity $\Delta Q_j(x) \equiv 2 s_j + 4 \ell_j(x) \pmod 8$ reduces the two-state amplitude equations to the exact $(3, 1)$ system, closed unconditionally by Lemma 5.4. $\square$

**Corollary 7.3 (Commuting Pauli-gadget theorem ($s = 0$)).** Every measurement-free circuit with pairwise commuting Pauli gadgets obeys $t \ge \delta(U)$ for arbitrary $h, a, n, U$.

*Proof.* Immediate specialization $s(A, B) = 0$ ($r(C_{\mathrm{mid}}) = 0$) of Theorem 7.2. $\square$

**Fact 7.4 (Exhaustive system-diagonal $1$-ancilla audit ($t_{\mathrm{anc}} \le 7$), $2$-ancilla strata, and complete $(3, 1)$ RM census).** Across all $1{,}086$ canonical $X$-first non-commuting words $Q \in \{X, Y, Z\}^{t_{\mathrm{anc}}}$ ($t_{\mathrm{anc}} = 2, \dots, 7$), every maximal stabilizer-axis subspace lies in $\mathcal{C}_3$ and satisfies $\delta(U_{\mathrm{anc}}) \le t_{\mathrm{anc}} - 2$ ($\max(\delta - t_{\mathrm{anc}}) = -2$ for $t_{\mathrm{anc}} = 3, \dots, 7$; in our deterministic basis representation, nonzero cubic moments first appear at $t_{\mathrm{anc}} = 5$ with $5$ subspaces, then $23$ at $t_{\mathrm{anc}} = 6$ and $223$ at $t_{\mathrm{anc}} = 7$). Auditing all $Z$-first non-commuting words yields $0, 4, 8, 60, 128, 1{,}140$ maximal $\mathcal{C}_3$ subspaces with zero violations of the $+2$ tax. Within the $2$-ancilla parity-phase moment model ($4 y_1 g_1 + 4 y_2 g_2$), any pair of distinct nonzero alternating forms $Q_{g_1} \neq Q_{g_2}$ requires $t_{\mathrm{anc}} \ge 8$ for all $n \ge 3$; at $(5, 2)$ all $16$ coupled flats are pure Clifford CZ and at $(6, 2)$ the $36$ coupled flats partition by exact normal-form set equality into $28$ CZ-coupled and $8$ single-parity wire-collapse ($y_1 \oplus y_2$) solutions; complete all-block-length RM decoding of all $1{,}040$ distinct $(3, 1)$ rank-$2$ ($k = 1$) kappa-tensors on $n = 4$ ($16$ tensors) and $n = 5$ ($1{,}024$ tensors) gives sharp $\max(\delta(\kappa) - N_{\mathrm{ker}}) = -4$.

### Table 6: Exact $\mathbb{Z}[\zeta_8]$ Unitary Witnesses and $1$-Ancilla Audit ($t_{\mathrm{anc}} \le 7$)

| Witness | $n$ | $a$ | $h$ | $t$ | $\delta(U)$ | $\dim$ | Structural Role |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Witness A (double-CCZ) | 5 | 1 | 4 | 12 | 11 | 64 | Sharp $(4, 1)$ Case 1 rank-$4$ bound $t = 2\nu + 2$ |
| Witness B (CCZ) | 3 | 1 | 3 | 11 | 7 | 16 | Sharp $(3, 1)$ $k = 1$ bound $t = 2\nu + 5$ |
| Witness C (commuting) | 3 | 2 | 4 | 8 | 7 | 32 | Entangled-frame $s = 0$ CCZ (Cor. 7.3) |
| Witness C (bipartite) | 3 | 2 | 5 | 11 | 7 | 32 | Entangled-frame $s = 1$ CCZ (Thm. 7.2) |
| Witness $k = 2$ cancel | 4 | 1 | 4 | 14 | 6 | 32 | Physical $(4, 1)$ rank-$4$ degree-$4$ cancellation (Thm. 6.4) |

| $t_{\mathrm{anc}}$ | $X$-first words | $X$-first $\mathcal{C}_3$ | $Z$-first $\mathcal{C}_3$ | Cubic subs. | $\max \delta$ | $\max \delta_{\mathrm{cubic}}$ | $\max(\delta - t_{\mathrm{anc}})$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 2 | 0 | 0 | 0 | 0 | 0 | --- |
| 3 | 8 | 2 | 4 | 0 | 1 | 0 | $-2$ |
| 4 | 26 | 14 | 8 | 0 | 2 | 0 | $-2$ |
| 5 | 80 | 34 | 60 | 5 | 3 | 1 | $-2$ |
| 6 | 242 | 386 | 128 | 23 | 4 | 2 | $-2$ |
| 7 | 728 | 706 | 1,140 | 223 | 5 | 3 | $-2$ |

---

## 8. Scope Boundaries and Open Problems

- **Open Problem 8.1:** Close the $2$-gate slack between $\delta(\kappa) \le N_{\mathrm{ker}} + 2$ and $\delta(\kappa) \le N_{\mathrm{ker}}$ in the $(4, 1)$ $k = 2$ cancellation regime for pure-cubic gates with $\Delta_{\mathrm{OP5}} \ge 8$ (and general diagonal $\mathcal{C}_3$ gates outside the radical-bound regime).
- **Open Problem 8.2:** Beyond the $(4, 1)$ $k = 2$ Strong-OP4 residual of Open Problem 8.1, extend measurement-free OP4 bounds to ordered two-layer seams with $s \ge 2$, ordered commuting-layer depth $\ge 3$ (longest path length $\ge 2$ in $\vec{\Gamma}$), circuits with system-$X$ back-action gadgets, or system-diagonal $1$-ancilla words at $t_{\mathrm{anc}} \ge 8$.
- **Open Problem 8.3:** Determine whether $\Phi : \widetilde{\mathcal{C}} \mapsto [\overline{T}_{\widetilde{\mathcal{C}}}]$ remains injective for $2m \ge 22$ and decide Mazumder Conjecture 43 for degree-$4$ spanning forests ($m \ge 9, n \ge 19$).

---

## Appendix A. Artifact Map, Core Lean 4 Mechanization, and Exact Replays

The standalone Lean 4 package (`lean/seamisotropy/`, `leanprover/lean4:v4.35.0`, zero `mathlib`, zero `sorry`, zero `native_decide`, zero `Classical.choice`) comprises 13 library submodules (13,078 lines) plus `SeamIsotropy.lean` (25 lines, total 13,103 lines excluding `axcheck.lean`), building cleanly across 16 Lake targets with 0 errors and 0 warnings. The frozen axiom audit `lean/seamisotropy/axcheck.log` checks all 804 public declarations (479 theorems and 325 definitions/types: 345 axiom-free, 118 `[propext]`, 16 `[Quot.sound]`, 325 `[propext, Quot.sound]`) plus a dynamic environment-wide sweep over all 2,507 `SeamIsotropy.*` declarations confirming exact bijection with the 804 listed public declarations and zero disallowed axioms.

### Table 7: Theorem-to-Lean Crosswalk (`SeamIsotropy`)

| Result | Submodule | Key Kernel Declarations | Status | Ax. |
| --- | --- | --- | --- | --- |
| Thm. 3.1 | `ParityMoments` | `even_pure_cubic_shrink`, `min_pure_cubic_length_odd` | K | PQ |
| Lem. 3.2 | `SelfDualEmbedding` | `all_ones_in_radical`, `canonical_quotient_puncture_independent`, `decomposable_has_radical` | K+T | PQ |
| Thm. 3.3 | `SelfDualEmbedding`, `RectGaussian` | `self_dual_subspace_to_parity_set`, `parity_set_to_self_dual_embedding`, `op5_tight_iff_self_dual_d4`, `universal_d4_of_minimal_tight`, `minimal_parity_list_is_reduced`, `rank_nullity_rect` | K+T | PQ |
| Prop. 3.5 | `SliceRankGriesmer` | `self_dual_contract_rank_formula`, `self_dual_contract_rank_saturation` | K | PQ |
| Facts 3.4, 4.4 | `WitnessCerts` | `cert_n6_D2`, `cert_n6_GF4`, `cert_n6_tri`, `cert_n7_G2_octonion`, `cert_n8_h18`, `cert_n8_i18_1`, `n8_f8_and_W_cross_ext_same_rank_hist`, `cert_n9_j20` | K+T | P, PQ |
| Cor. 3.6 | `WitnessCerts` | `g22Code`, `cert_golay_g22_dmin_ge_6`, `cert_golay_g22_puncture_match`, `cert_n10_golay_g22_parity_set`, `G24Code`, `cert_golay_G24_dmin_ge_8`, `cert_golay_G24_puncture_match`, `cert_n11_golay_G24_parity_set` | K+T | PQ |
| Thm. 4.1 | `LineCubicAllN` | `line_cubic_tight_all_n` | K+T | PQ |
| Lem. 4.2 | `SliceRankGriesmer`, `RectGaussian` | `wt_ge_rank_add_two`, `matRank_trans` | K+T | PQ |
| Prop. 4.3 | `SliceRankGriesmer` | `mod4_parity_dichotomy`, `code_krawtchouk_k1_zero`, `macwilliams_n6_a4_ge_10`, `macwilliams_n7_a4_ge_9` | K+T | PQ |
| Thm. 4.5 | `SliceRankGriesmer` | `griesmer_bound_f2`, `griesmerSum_exact_popCount`, `uniform_rank_2k_defect_exact`, `fieldTraceCubic_rank_ge_2k`, `fieldTraceCubic_defect_lower_bound`, `gf4_defect_lower_bound` | K+T | PQ |
| Prop. 4.6 | `TriorthogonalBridge` | `iso3_iff_triorthogonal`, `iso2_iff_schur_sq_in_dual`, `iso2_iff_schur_sq_in_Cp`, `wt4_disjoint_in_2iso` | K+T | PQ |
| Thm. 5.1 | `WireRankAndStrata` | `wire_rank_step`, `wireRankTrace_sound`, `rho_one_all_ranks_one` | K+T | PQ |
| Lem. 5.2 | `Z8Ring`, `WireRankAndStrata` | `even_line_unit_sum_rigidity`, `odd_line_unit_sum_rigidity`, `classify_h2`, `classify_h3`, `h3_transfer_phase_law` | K+T | P, PQ |
| Thm. 5.3 | `WireRankAndStrata`, `OP4Witnesses` | `h3_k1_sharp_nu_bounds`, `h3_k1_general_joint_gram_bound`, `witnessB_exact_unitary` | K+T | P, PQ |
| Lem. 5.4 | `BucketSplice` | `bucket_parities_all_odd`, `general_gadget_splice`, `bucket_splice_all_n`, `bucket_splice_pure_cubic_all_n` | K | PQ |
| Thm. 5.5 | `WireRankAndStrata` | `h3_strong_op4_k0_all_n`, `h3_strong_op4_k1_all_n`, `h3_strong_op4_k1_general_moments` | K+T | P, PQ |
| Prop. 6.1, Lem. 6.2 | `Z8Ring`, `BucketSplice`, `QuadSplitting` | `classify_h4`, `h4_parity_counts`, `h4_case2_angle_law`, `affine_xor_shift_phasePoly`, `quad_split_rank2`, `quad_split_rank4`, `quad_split_rank_ge6`, `quad_product_splitting_all_n` | K+T | P, PQ |
| Thms. 6.3–6.4 | `BucketSplice`, `QuadSplitting`, `WireRankAndStrata`, `OP4Witnesses` | `h4_nonconstant_affine_mod8_id`, `h4_hybrid_switch_mod8_id`, `case3_splice_all_n`, `k3_parity_obstruction_all_n`, `k2_deg4_cancel_cubic_all_n`, `bucket_splice_rank4_all_n`, `sylvester_rank_ineq`, `joint_gram_rank_bound`, `h4_case1_rank2k_sharp_nu_bound`, `h4_k2_joint_gram_surpluses`, `h4_k2_pf0_pf1_weak_op4_surpluses`, `h4_case1_a2_zero_strong_op4`, `h4_case2_k1_strong_op4`, `h4_k2_deg4_cancel_splice_all_n`, `h4_case3_strong_op4`, `witnessA_exact_unitary`, `witnessD_exact_unitary`, `witnessE_pf0_gen_clean_action`, `witnessF_pf0_pure_clean_action`, `witnessG_pf1_gen_clean_action`, `witnessH_pf1_pure_clean_action`, `witnessEFGH_c3_nu6_ranks` | K+T | P, PQ |
| Lem. 7.1, Thm. 7.2, Cor. 7.3 | `WireRankAndStrata`, `OP4Witnesses` | `seamRank`, `seamRank_symp_invariant`, `seamRank_le_hadamard_rank`, `seamRank_zero_iff`, `seamRank_one_hyperbolic_decomp`, `theorem4_commuting_pointwise`, `theorem4B_case_B1`, `theorem4B_case_B2_phase_law`, `witnessC_exact_unitary` | K+T | 0, P, PQ |
| Fact 7.4 | Replays | Exact X-first (1,086) and Z-first 1-ancilla audits, 2-ancilla AND, (5,2)/(6,2) transfer, complete 1,040-tensor (3,1) RM census (Table 8) | R | n/a |

### Table 8: Deterministic Verification Suite (`verification/`)

| Script | Scope | Exact Verified Outcome |
| --- | --- | --- |
| `verify_self_dual_op5.py` | Fact 3.4 ($n \le 7$), Thms. 3.1–3.3 | Pless mass certification ($2m = 8, \dots, 20$); all 20 nonzero orbits ($n = 3, \dots, 7$; $n = 7$ sum 34,359,738,367); exact $\delta$ and parity sets |
| `verify_tight_census_golay.py` | Fact 3.4 ($n = 8, 9$), Prop. 3.5, Cor. 3.6, Prop. 4.6 | All 13 indecomposable self-dual codes ($2m \le 20$) injective; $n = 8$ (2) and $n = 9$ (6, incl. $j_{20}$) tight censuses; universal slice-rank check; Golay $g_{22}$ and $\mathcal{G}_{24}$ $\mathrm{low} = 0$ saturation (1,023 and 2,047 cosets); exact $d_{16}^+/d_{20}^+$ Schur-square distributions |
| `verify_line_cubic_and_defect.py` | Thms. 4.1, 4.5, Prop. 4.3, Fact 4.4 | Line cubic $f_n$ ($n = 3, \dots, 30$); closed-form MacWilliams ($n = 6, 7$) and shadow necessity ($O_{7.10}$, $C^{(4)}$); exact rational $\mathrm{fl}_{\mathrm{MW}}$ on $n \le 7$ (9/9 and 9/11 exact); $W_{\mathrm{cross,ext}}$ spectral match; exact digit-sum $g(k) = 7k + 1 - s_2(k)$ ($k \le 499$) |
| `verify_op4_z8_transfer.py` | Thm. 5.1, Lem. 5.2, Prop. 6.1, Thm. 6.4 | Exact $\mathbb{Z}[\zeta_8]$ transfer censuses ($h = 2, 3, 4, 5$: 2, 4, 56, 240 solutions); 4-$T$ CCZ measurement diagnostic; all 5 core unitary witnesses plus all 4 sharp $n = 6$ $k = 2$ witnesses ($t = 16, 19, 18, 23$) |
| `verify_op4_strata_splices.py` | Lems. 5.4, 6.2, 7.1, Thms. 5.3, 5.5, 6.3, 6.4 | 19 zero-shared-tail $t' = 16$ bucket-splice checks + glued $n = 15$; complete 1,040-tensor $(3, 1)$ RM census ($\max = -4$) and sharp $(3, 1)$ $\mathrm{floor} + 4$ check; quadratic-product splitting (1,890 pairs at $n = 4$); Case-3 splice (65,536 at $n = 3$ + 100 at $n = 6$); $K_3$-parity (0/32,768); rank-4 splice (120 trials); 60 intrinsic seam-rank trials; 256 Pauli-linearity checks |
| `verify_op4_one_ancilla.py` | Fact 7.4 | All X-first (1,086) and Z-first (1,086) non-commuting 1-ancilla words ($t_{\mathrm{anc}} = 2, \dots, 7$, $\max(\delta - t_{\mathrm{anc}}) = -2$, 3,258 total across all axes); basis-sensitivity check; 2-ancilla joint AND ($\ge 8$); $(5, 2)$ and $(6, 2)$ 2-wire transfer (0 exotic flats, normal-form set equality) |

### Reproduction Commands

```sh
cd lean/seamisotropy && lake build && lake env lean axcheck.lean
cd ../..
python -B -X utf8 verification/run_all.py --verify
python -B -X utf8 verification/independent/rebuild_facts.py
python -B -X utf8 paper/verify_paper_numbers.py --mutate
python -B -X utf8 paper/build_paper.py --self-test
python -B -X utf8 paper/build_paper.py --compile-only
```
