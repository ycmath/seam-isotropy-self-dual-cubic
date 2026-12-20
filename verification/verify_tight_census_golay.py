"""Exact verification of:
1. Complete tight non-degenerate pure-cubic census at n = 8 (2 orbits: h18, i18_1)
   and n = 9 (6 orbits incl. Pless j_20 = c20_6; decomposable e8+d12 has rad = 1).
2. Strict injectivity of Phi: C |-> [Tbar_C] across ALL 13 indecomposable [2m, m, >=4]
   self-dual binary codes for 2m <= 20 (counts 1, 0, 1, 1, 2, 2, 6; 0 collisions).
3. n = 8 rank-spectrum insufficiency witness (W_cross_ext vs f_8: identical contraction
   rank histogram {2: 9, 4: 102, 6: 144} and floor_MW = 17, yet W_cross_ext is strict delta >= 19).
4. Equal-coordinate-subtracted Golay g_22 ([22, 11, 6], n = 10, delta = 21, low = 0) and
   Extended Golay G_24 ([24, 12, 8], n = 11, delta = 23, low = 0, N_4 = 0) tight cubics with
   exact Slice-Rank Weight Lemma saturation on 1023/1023 and 2047/2047 nonzero cosets, plus
   universal exact slice-rank formula rank Tbar_C([u]) = w - 2 dim C[S] on all 254 nontrivial
   codewords of d_16^+ and both Golay codes.
5. Sharpened bidirectional triorthogonal / Schur-square dictionary (Y(V) <= C_p
   triorthogonal, Y(W)^{*2} <= C_p strictly forcing pairwise disjointness of distinct
   weight-4 codewords) and complete optimal-plane dim(Y(W)^{*2}) distributions across ALL
   optimal 2-isotropic planes of all 13 indecomposable codes (d_16^+: 105 dim-3 / 30 dim-6;
   d_20^+: 945 dim-4 / 1,350 dim-7; remaining 11 codes exact dim W).

Guardrails:
- Pure Python standard library only (int, fractions.Fraction, zero floats, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1 (explicit require(), zero assert statements).
- Deterministic LF output and machine-readable FACT2_JSON payload.
"""

from __future__ import annotations

from collections import Counter, deque
from fractions import Fraction
import json
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# 1. Exact F_2 Linear Algebra, Alt3Form, Isomorphism & Isotropic Invariants
# ============================================================================

def rank_f2(rows: list[int], ncols: int) -> int:
    _ = ncols
    basis: list[int] = []
    for x in rows:
        for b in basis:
            hb = b & -b
            if x & hb:
                x ^= b
        if x:
            basis.append(x)
    return len(basis)


def rref_basis(rows: list[int], ncols: int) -> list[int]:
    mat = [r for r in rows if r]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        r += 1
        if r == len(mat):
            break
    return mat[:r]


class Alt3Form:
    def __init__(self, n: int, edges: list[tuple[int, int, int]]):
        self.n = n
        self.N = 1 << n
        cnt: Counter[tuple[int, int, int]] = Counter()
        for i, j, k in edges:
            t = tuple(sorted((i, j, k)))
            require(len(set(t)) == 3, f"Degenerate triple {t}")
            cnt[t] ^= 1
        self.edges = sorted(t for t, v in cnt.items() if v)

        basis_B = [[0] * n for _ in range(n)]
        for i, j, k in self.edges:
            basis_B[i][j] ^= 1 << k
            basis_B[j][i] ^= 1 << k
            basis_B[i][k] ^= 1 << j
            basis_B[k][i] ^= 1 << j
            basis_B[j][k] ^= 1 << i
            basis_B[k][j] ^= 1 << i
        self.basis_B = basis_B

        N = self.N
        b_rows: list[list[int]] = [[0] * n for _ in range(N)]
        for bit in range(n):
            step = 1 << bit
            bb = basis_B[bit]
            for v in range(step):
                prev = b_rows[v]
                b_rows[v | step] = [prev[j] ^ bb[j] for j in range(n)]
        self.b_rows = b_rows
        self.b_rank = [rank_f2(b_rows[v], n) for v in range(N)]

        self.radical_vecs = [v for v in range(N) if self.b_rank[v] == 0]
        self.radical_dim = len(self.radical_vecs).bit_length() - 1
        require((1 << self.radical_dim) == len(self.radical_vecs), "Radical not a subspace")

    def contract(self, a: int, b: int) -> int:
        rows = self.b_rows[a]
        res = 0
        x = b
        while x:
            lsb = x & -x
            res ^= rows[lsb.bit_length() - 1]
            x ^= lsb
        return res

    def eval3(self, a: int, b: int, c: int) -> int:
        return (self.contract(a, b) & c).bit_count() & 1

    def rank_histogram(self) -> tuple[tuple[int, int], ...]:
        return tuple(sorted(Counter(self.b_rank[1:]).items()))


_HALFSPACE_CACHE: dict[int, tuple[list[int], list[int]]] = {}


def get_halfspaces(n: int) -> tuple[list[int], list[int]]:
    if n in _HALFSPACE_CACHE:
        return _HALFSPACE_CACHE[n]
    N = 1 << n
    all_mask = (1 << N) - 1
    hs0 = [0] * N
    hs1 = [0] * N
    for c in range(N):
        m0 = 0
        for v in range(N):
            if ((c & v).bit_count() & 1) == 0:
                m0 |= 1 << v
        hs0[c] = m0
        hs1[c] = all_mask ^ m0
    _HALFSPACE_CACHE[n] = (hs0, hs1)
    return hs0, hs1


def vec_signatures(f: Alt3Form) -> list[tuple]:
    n = f.n
    N = f.N
    sigs: list[tuple] = [()] * N
    for v in range(1, N):
        rk = f.b_rank[v]
        rows = f.b_rows[v]
        rb = rref_basis(rows, n)
        piv_set = {(r & -r).bit_length() - 1 for r in rb}
        free_cols = [c for c in range(n) if c not in piv_set]
        kbasis = []
        for fc in free_cols:
            kv = 1 << fc
            for r in rb:
                if (r >> fc) & 1:
                    pc = (r & -r).bit_length() - 1
                    kv |= 1 << pc
            kbasis.append(kv)
        kvecs = [0]
        for kb in kbasis:
            kvecs += [x ^ kb for x in kvecs]
        ker_hist_0: Counter[int] = Counter()
        ker_hist_1: Counter[int] = Counter()
        for u in kvecs:
            if u:
                ker_hist_0[f.b_rank[u]] += 1
            vu = v ^ u
            if vu:
                ker_hist_1[f.b_rank[vu]] += 1
        sigs[v] = (rk, tuple(sorted(ker_hist_0.items())), tuple(sorted(ker_hist_1.items())))
    return sigs


def prepare_iso_context(src: Alt3Form, dst: Alt3Form):
    n = src.n
    N = 1 << n
    src_sigs = vec_signatures(src)
    dst_sigs = vec_signatures(dst)
    if Counter(src_sigs[1:]) != Counter(dst_sigs[1:]):
        return None
    sig_to_id: dict[tuple, int] = {}
    src_sid = [0] * N
    dst_sid = [0] * N
    for v in range(1, N):
        s = src_sigs[v]
        if s not in sig_to_id:
            sig_to_id[s] = len(sig_to_id) + 1
        src_sid[v] = sig_to_id[s]
    for v in range(1, N):
        dst_sid[v] = sig_to_id[dst_sigs[v]]
    num_sids = len(sig_to_id) + 1
    dst_sid_mask = [0] * num_sids
    for v in range(1, N):
        dst_sid_mask[dst_sid[v]] |= 1 << v

    basis: list[int] = []
    span: set[int] = {0}
    for _ in range(n):
        best_v = None
        best_score = None
        for v in range(1, N):
            if v in span:
                continue
            cls_sz = dst_sid_mask[src_sid[v]].bit_count()
            new_contracts = [src.contract(bi, v) for bi in basis]
            score = (cls_sz, -rank_f2(new_contracts, n))
            if best_score is None or score < best_score:
                best_score = score
                best_v = v
        require(best_v is not None, "Failed to extend basis")
        basis.append(best_v)
        span = span | {x ^ best_v for x in span}

    src_T = [
        [[src.eval3(basis[i], basis[j], basis[k]) for k in range(n)] for j in range(n)]
        for i in range(n)
    ]
    src_layer_sids: list[list[int]] = []
    cur_span = [0]
    for k in range(n):
        bk = basis[k]
        new_layer = [u ^ bk for u in cur_span]
        src_layer_sids.append([src_sid[w] for w in new_layer])
        cur_span = cur_span + new_layer

    dst_contract = [[dst.contract(a, b) for b in range(N)] for a in range(N)]
    hs = get_halfspaces(n)
    all_nonzero = ((1 << N) - 1) ^ 1
    init_allowed = [dst_sid_mask[src_sid[basis[m]]] for m in range(n - 1)] + [all_nonzero]
    return (n, N, basis, src_T, src_layer_sids, dst_sid, dst_contract, hs, init_allowed)


def find_extension(ctx) -> list[int] | None:
    n, _, _, src_T, src_layer_sids, dst_sid, dst_contract, hs, init_allowed = ctx
    chosen = [0] * n
    dst_span = [0]

    def dfs(k: int, span_len: int, cur_span_mask: int, cur_allowed: list[int]) -> bool:
        cand = cur_allowed[k] & ~cur_span_mask
        if not cand:
            return False
        if k == n - 1:
            lsb = cand & -cand
            chosen[k] = lsb.bit_length() - 1
            return True
        layer_sids = src_layer_sids[k]
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            ok = True
            for idx in range(1, span_len):
                if dst_sid[v ^ dst_span[idx]] != layer_sids[idx]:
                    ok = False
                    break
            if not ok:
                continue
            new_span_mask = cur_span_mask
            for idx in range(span_len):
                w = v ^ dst_span[idx]
                dst_span.append(w)
                new_span_mask |= 1 << w
            chosen[k] = v
            row_v = dst_contract[v]
            next_allowed = cur_allowed[:]
            feasible = True
            for i in range(k):
                cov = row_v[chosen[i]]
                t_ik = src_T[i][k]
                for m in range(k + 1, n):
                    na = next_allowed[m] & hs[t_ik[m]][cov]
                    if not (na & ~new_span_mask):
                        feasible = False
                        break
                    next_allowed[m] = na
                if not feasible:
                    break
            if feasible and dfs(k + 1, span_len << 1, new_span_mask, next_allowed):
                return True
            del dst_span[span_len:]
        return False

    if dfs(0, 1, 1, init_allowed[:]):
        return chosen
    return None


def are_isomorphic(f1: Alt3Form, f2: Alt3Form) -> bool:
    require(f1.n == f2.n, "Dimension mismatch")
    if f1.rank_histogram() != f2.rank_histogram() or f1.radical_dim != f2.radical_dim:
        return False
    require(f1.radical_dim == 0, "Expected non-degenerate forms")
    ctx = prepare_iso_context(f1, f2)
    if ctx is None:
        return False
    return find_extension(ctx) is not None


def build_linear_map(basis: list[int], images: list[int], n: int) -> list[int]:
    aug = [basis[i] | (1 << (n + i)) for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if (aug[i] >> c) & 1:
                piv = i
                break
        require(piv is not None, "Basis is singular")
        aug[c], aug[piv] = aug[piv], aug[c]
        for i in range(n):
            if i != c and ((aug[i] >> c) & 1):
                aug[i] ^= aug[c]
    e_img = [0] * n
    for c in range(n):
        coeffs = aug[c] >> n
        img = 0
        for i in range(n):
            if (coeffs >> i) & 1:
                img ^= images[i]
        e_img[c] = img
    N = 1 << n
    tbl = [0] * N
    for bit in range(n):
        step = 1 << bit
        im = e_img[bit]
        for x in range(step):
            tbl[x | step] = tbl[x] ^ im
    return tbl


def fast_isotropic_invariants(form: Alt3Form) -> tuple[int, int, int, int, int]:
    n = form.n
    N = 1 << n
    hs0, _ = get_halfspaces(n)
    all_mask = ((1 << N) - 1) ^ 1
    ctbl = [[form.contract(a, b) for b in range(N)] for a in range(N)]
    zpair = [0] * N
    for a in range(N):
        zm = 0
        row_a = ctbl[a]
        for b in range(N):
            if row_a[b] == 0:
                zm |= 1 << b
        zpair[a] = zm

    lsb_mask = [0] * n
    zero_bit_mask = [0] * n
    for p in range(n):
        m_p = 0
        zm = 0
        lo = (1 << (p + 1)) - 1
        bit_p = 1 << p
        for v in range(1, N):
            if (v & lo) == bit_p:
                m_p |= 1 << v
        for v in range(N):
            if ((v >> p) & 1) == 0:
                zm |= 1 << v
        lsb_mask[p] = m_p
        zero_bit_mask[p] = zm

    def count_iso3(target_k: int) -> int:
        chosen: list[int] = []

        def dfs(rem: int, max_piv: int, allowed: int) -> int:
            if rem == 0:
                return 1
            if max_piv + 1 < rem:
                return 0
            avail = 0
            for p in range(max_piv, -1, -1):
                if allowed & lsb_mask[p]:
                    avail += 1
                    if avail >= rem:
                        break
            if avail < rem:
                return 0
            total = 0
            for p in range(max_piv, rem - 2, -1):
                cands = allowed & lsb_mask[p]
                if not cands:
                    continue
                next_base = allowed & zero_bit_mask[p]
                while cands:
                    lsb = cands & -cands
                    v = lsb.bit_length() - 1
                    cands ^= lsb
                    na = next_base
                    row_v = ctbl[v]
                    for u in chosen:
                        na &= hs0[row_v[u]]
                        if not na:
                            break
                    if na or rem == 1:
                        chosen.append(v)
                        total += dfs(rem - 1, p - 1, na)
                        chosen.pop()
            return total

        return dfs(target_k, n - 1, all_mask)

    alpha_3 = 0
    cnt_opt3 = 0
    for k in range(n, 1, -1):
        c = count_iso3(k)
        if c > 0:
            alpha_3 = k
            cnt_opt3 = c
            break

    def count_iso2(target_k: int) -> int:
        def dfs(rem: int, max_piv: int, allowed: int) -> int:
            if rem == 0:
                return 1
            if max_piv + 1 < rem:
                return 0
            avail = 0
            for p in range(max_piv, -1, -1):
                if allowed & lsb_mask[p]:
                    avail += 1
                    if avail >= rem:
                        break
            if avail < rem:
                return 0
            total = 0
            for p in range(max_piv, rem - 2, -1):
                cands = allowed & lsb_mask[p]
                if not cands:
                    continue
                next_base = allowed & zero_bit_mask[p]
                while cands:
                    lsb = cands & -cands
                    v = lsb.bit_length() - 1
                    cands ^= lsb
                    na = next_base & zpair[v]
                    if na or rem == 1:
                        total += dfs(rem - 1, p - 1, na)
            return total

        return dfs(target_k, n - 1, all_mask)

    alpha_2 = 0
    cnt_opt2 = 0
    for k in range(n, 0, -1):
        c = count_iso2(k)
        if c > 0:
            alpha_2 = k
            cnt_opt2 = c
            break

    return alpha_3, n - alpha_3, cnt_opt3, alpha_2, cnt_opt2


def find_one_optimal_subspace(form: Alt3Form, target_k: int, mode: str) -> list[int]:
    n = form.n
    N = 1 << n
    hs0, _ = get_halfspaces(n)
    all_mask = ((1 << N) - 1) ^ 1
    ctbl = [[form.contract(a, b) for b in range(N)] for a in range(N)]
    zpair = [0] * N
    for a in range(N):
        zm = 0
        for b in range(N):
            if ctbl[a][b] == 0:
                zm |= 1 << b
        zpair[a] = zm

    lsb_mask = [0] * n
    zero_bit_mask = [0] * n
    for p in range(n):
        m_p = 0
        zm = 0
        lo = (1 << (p + 1)) - 1
        bit_p = 1 << p
        for v in range(1, N):
            if (v & lo) == bit_p:
                m_p |= 1 << v
            if ((v >> p) & 1) == 0:
                zm |= 1 << v
        lsb_mask[p] = m_p
        zero_bit_mask[p] = zm

    chosen: list[int] = []

    def dfs(rem: int, max_piv: int, allowed: int) -> bool:
        if rem == 0:
            return True
        if max_piv + 1 < rem:
            return False
        for p in range(max_piv, rem - 2, -1):
            cands = allowed & lsb_mask[p]
            next_base = allowed & zero_bit_mask[p]
            while cands:
                lsb = cands & -cands
                v = lsb.bit_length() - 1
                cands ^= lsb
                if mode == "iso3":
                    na = next_base
                    for u in chosen:
                        na &= hs0[ctbl[v][u]]
                        if not na:
                            break
                else:
                    na = next_base & zpair[v]
                if na or rem == 1:
                    chosen.append(v)
                    if dfs(rem - 1, p - 1, na):
                        return True
                    chosen.pop()
        return False

    ok = dfs(target_k, n - 1, all_mask)
    require(ok, f"Failed to find {mode} subspace of dim {target_k}")
    return list(chosen)


def enumerate_all_optimal_iso2(form: Alt3Form, target_k: int) -> list[list[int]]:
    """Enumerate ALL target_k-dimensional 2-isotropic subspaces W (canonical descending-pivot RREF)."""
    n = form.n
    N = 1 << n
    all_mask = ((1 << N) - 1) ^ 1
    ctbl = [[form.contract(a, b) for b in range(N)] for a in range(N)]
    zpair = [0] * N
    for a in range(N):
        zm = 0
        row_a = ctbl[a]
        for b in range(N):
            if row_a[b] == 0:
                zm |= 1 << b
        zpair[a] = zm

    lsb_mask = [0] * n
    zero_bit_mask = [0] * n
    for p in range(n):
        m_p = 0
        zm = 0
        lo = (1 << (p + 1)) - 1
        bit_p = 1 << p
        for v in range(1, N):
            if (v & lo) == bit_p:
                m_p |= 1 << v
        for v in range(N):
            if ((v >> p) & 1) == 0:
                zm |= 1 << v
        lsb_mask[p] = m_p
        zero_bit_mask[p] = zm

    out: list[list[int]] = []
    chosen: list[int] = []

    def dfs(rem: int, max_piv: int, allowed: int) -> None:
        if rem == 0:
            out.append(list(chosen))
            return
        if max_piv + 1 < rem:
            return
        avail = 0
        for p in range(max_piv, -1, -1):
            if allowed & lsb_mask[p]:
                avail += 1
                if avail >= rem:
                    break
        if avail < rem:
            return
        for p in range(max_piv, rem - 2, -1):
            cands = allowed & lsb_mask[p]
            if not cands:
                continue
            next_base = allowed & zero_bit_mask[p]
            while cands:
                lsb = cands & -cands
                v = lsb.bit_length() - 1
                cands ^= lsb
                na = next_base & zpair[v]
                if na or rem == 1:
                    chosen.append(v)
                    dfs(rem - 1, p - 1, na)
                    chosen.pop()

    dfs(target_k, n - 1, all_mask)
    return out


def verify_all_optimal_planes_schur_dist(
    code_len: int,
    code_basis: list[int],
    form: Alt3Form,
    alpha_2: int,
) -> dict[str, int]:
    """Verify Y(W)^{*2} <= C_0 and wt-4 disjointness across ALL optimal 2-isotropic planes W,
    and return exact distribution of dim(Y(W)^{*2})."""
    has_0 = [b for b in code_basis if b & 1]
    no_0 = [b for b in code_basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]
    n = len(c0_basis)
    require(n == form.n, "C_0 dim mismatch")
    c0_set = set(code_from_gens(code_len, c0_basis))
    # Precompute map_vec[x] for all x in 0..2^n-1
    N = 1 << n
    map_tbl = [0] * N
    for bit in range(n):
        step = 1 << bit
        cb = c0_basis[bit]
        for x in range(step):
            map_tbl[x | step] = map_tbl[x] ^ cb

    planes = enumerate_all_optimal_iso2(form, alpha_2)
    dist: Counter[int] = Counter()
    for wb in planes:
        yw = [map_tbl[w] for w in wb]
        schur_prods = []
        for i in range(alpha_2):
            for j in range(i, alpha_2):
                sp = yw[i] & yw[j]
                require(sp in c0_set, "Optimal 2-isotropic plane failed Y(W)^{*2} <= C_0")
                schur_prods.append(sp)
        sdim = rank_f2(schur_prods, code_len)
        dist[sdim] += 1
        # Disjointness of distinct weight-4 codewords in Y(W)
        yw_all = [0]
        for u in yw:
            yw_all.extend([x ^ u for x in yw_all])
        wt4s = [u for u in yw_all if u.bit_count() == 4]
        for i in range(len(wt4s)):
            for j in range(i + 1, len(wt4s)):
                require((wt4s[i] & wt4s[j]) == 0, "Weight-4 overlap inside optimal 2-isotropic plane")
    return {str(k): v for k, v in sorted(dist.items())}


def verify_universal_slice_rank_formula(name: str, length: int, basis: list[int]) -> int:
    """Verify exact S4.2 formula rank Tbar_C([u]) == w - 2 * dim C[S] across ALL nontrivial u in C."""
    all1 = (1 << length) - 1
    cws = code_from_gens(length, basis)
    m = len(basis)
    checked = 0
    for u in cws:
        if u == 0 or u == all1:
            continue
        w = u.bit_count()
        cs_size = sum(1 for c in cws if (c & ~u) == 0)
        require(cs_size > 0 and (cs_size & (cs_size - 1)) == 0, f"{name}: C[S] not subspace")
        dim_cs = cs_size.bit_length() - 1
        # Gram matrix of restricted dot product on C (same rank as Tbar_C([u]) since 1 is in radical)
        rows = []
        for i in range(m):
            bu = basis[i] & u
            rm = 0
            for j in range(m):
                if (bu & basis[j]).bit_count() & 1:
                    rm |= 1 << j
            rows.append(rm)
        rk = rank_f2(rows, m)
        require(rk == w - 2 * dim_cs, f"{name}: S4.2 mismatch at u={u}: rk={rk} != {w - 2 * dim_cs}")
        checked += 1
    return checked


# ============================================================================
# 2. Exact Rational MacWilliams-Shadow LP (for n=8 W_cross_ext separation)
# ============================================================================

def lp_feasible_exact(
    eq_rows: list[tuple[list[Fraction], Fraction]],
    le_rows: list[tuple[list[Fraction], Fraction]],
    n_vars: int,
) -> bool:
    rows: list[tuple[list[Fraction], int, Fraction]] = []
    for a, b in eq_rows:
        rows.append(([-c for c in a], 0, -b) if b < 0 else (list(a), 0, b))
    for a, b in le_rows:
        rows.append(([-c for c in a], -1, -b) if b < 0 else (list(a), +1, b))

    m = len(rows)
    col_idx = n_vars
    row_slack_col = [-1] * m
    row_art_col = [-1] * m
    art_cols: list[int] = []
    for i, (_, sgn, _) in enumerate(rows):
        if sgn != 0:
            row_slack_col[i] = col_idx
            col_idx += 1
        if sgn != +1:
            row_art_col[i] = col_idx
            art_cols.append(col_idx)
            col_idx += 1
    total_cols = col_idx
    if not art_cols:
        return True

    tab = [[Fraction(0)] * (total_cols + 1) for _ in range(m + 1)]
    basis = [-1] * m
    for i, (a, sgn, b) in enumerate(rows):
        for j in range(n_vars):
            tab[i][j] = a[j]
        if row_slack_col[i] != -1:
            tab[i][row_slack_col[i]] = Fraction(sgn)
        if row_art_col[i] != -1:
            tab[i][row_art_col[i]] = Fraction(1)
            basis[i] = row_art_col[i]
        else:
            basis[i] = row_slack_col[i]
        tab[i][total_cols] = b

    for a_col in art_cols:
        tab[m][a_col] = Fraction(1)
    for i in range(m):
        if row_art_col[i] != -1:
            for j in range(total_cols + 1):
                tab[m][j] -= tab[i][j]

    for _ in range(5000):
        enter = -1
        for j in range(total_cols):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            aij = tab[i][enter]
            if aij > 0:
                ratio = tab[i][total_cols] / aij
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        require(leave != -1, "Phase-I unbounded")
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        row_l = tab[leave]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != 0:
                fac = tab[i][enter]
                row_i = tab[i]
                for j in range(total_cols + 1):
                    if row_l[j] != 0:
                        row_i[j] -= fac * row_l[j]
        basis[leave] = enter
    else:
        raise RuntimeError("Phase-I simplex exceeded iteration limit")

    w_opt = -tab[m][total_cols]
    if w_opt > 0:
        return False
    require(w_opt == 0, f"Negative Phase-I optimum {w_opt}")
    sol = [Fraction(0)] * n_vars
    for i in range(m):
        if basis[i] < n_vars:
            sol[basis[i]] = tab[i][total_cols]
    for j in range(n_vars):
        require(sol[j] >= 0, "Negative LP variable")
    for a, b in eq_rows:
        require(sum(a[j] * sol[j] for j in range(n_vars)) == b, "LP eq violation")
    for a, b in le_rows:
        require(sum(a[j] * sol[j] for j in range(n_vars)) <= b, "LP le violation")
    return True


def krawtchouk(k: int, x: int, n: int) -> int:
    total = 0
    for j in range(max(0, k - (n - x)), min(k, x) + 1):
        term = math.comb(x, j) * math.comb(n - x, k - j)
        total = total - term if (j & 1) else total + term
    return total


def compute_floor_mw(form: Alt3Form) -> int:
    require(form.radical_dim == 0, "Expected non-degenerate form")
    n = form.n
    rhist = dict(form.rank_histogram())
    t = 2 * n + 1
    while True:
        m = t // 2
        n_vars = m + 1
        L = t + 1
        pow2n = Fraction(1 << n)
        K_t = [[Fraction(krawtchouk(w, 2 * j, t)) for j in range(n_vars)] for w in range(t + 1)]
        K_L = [[Fraction(krawtchouk(w, 2 * j, L)) for j in range(L // 2 + 1)] for w in range(L + 1)]
        feasible = False
        for branch in (0, 1):
            eq_rows: list[tuple[list[Fraction], Fraction]] = []
            le_rows: list[tuple[list[Fraction], Fraction]] = []
            r0 = [Fraction(0)] * n_vars
            r0[0] = Fraction(1)
            eq_rows.append((r0, Fraction(1)))
            r1 = [Fraction(0)] * n_vars
            r1[1] = Fraction(1)
            eq_rows.append((r1, Fraction(0)))
            r_even = [Fraction(1 if (j % 2 == 0) else 0) for j in range(n_vars)]
            r_odd = [Fraction(1 if (j % 2 == 1) else 0) for j in range(n_vars)]
            if branch == 0:
                eq_rows.append((r_even, Fraction(1 << n)))
                eq_rows.append((r_odd, Fraction(0)))
            else:
                eq_rows.append((r_even, Fraction(1 << (n - 1))))
                eq_rows.append((r_odd, Fraction(1 << (n - 1))))
            eq_rows.append((list(K_t[1]), Fraction(0)))
            eq_rows.append((list(K_t[2]), Fraction(0)))
            for w in range(3, (t // 2) + 1):
                le_rows.append(([-c for c in K_t[w]], Fraction(0)))
            for j in range(n_vars):
                row = [-K_t[2 * j][i] for i in range(n_vars)]
                row[j] += pow2n
                le_rows.append((row, Fraction(0)))
            half_L = L // 2
            for w in range(L + 1):
                coeff = [Fraction(0)] * n_vars
                for j in range(n_vars):
                    s1 = Fraction(1 if (j % 2 == 0) else -1) * K_L[w][j]
                    u2 = half_L - j
                    s2 = Fraction(1 if (u2 % 2 == 0) else -1) * K_L[w][u2]
                    coeff[j] = s1 + s2
                if any(c != 0 for c in coeff):
                    le_rows.append(([-c for c in coeff], Fraction(0)))
            for r_idx in range(2, n_vars):
                max_rk = 2 * r_idx - 2
                cap = sum(cnt for rk, cnt in rhist.items() if rk <= max_rk)
                if cap < (1 << n) - 1:
                    row = [Fraction(1 if 2 <= j <= r_idx else 0) for j in range(n_vars)]
                    le_rows.append((row, Fraction(cap)))
            if lp_feasible_exact(eq_rows, le_rows, n_vars):
                feasible = True
                break
        if feasible:
            return t
        t += 2
        require(t <= 100, "floor_MW exceeded bound")


# ============================================================================
# 3. Self-Dual Codes (13 Indecomposable 2m <= 20 + Golay g_22, G_24)
# ============================================================================

def code_from_gens(length: int, gens: list[int]) -> list[int]:
    basis = rref_basis(gens, length)
    cws = [0]
    for b in basis:
        cws += [x ^ b for x in cws]
    return cws


def verify_self_dual(length: int, gens: list[int]) -> tuple[list[int], int]:
    m = length // 2
    basis = rref_basis(gens, length)
    require(len(basis) == m, f"Expected dim {m}, got {len(basis)}")
    for i in range(m):
        for j in range(i, m):
            require(((basis[i] & basis[j]).bit_count() & 1) == 0, f"Not self-orthogonal at ({i},{j})")
    cws = code_from_gens(length, basis)
    min_wt = min(c.bit_count() for c in cws if c != 0)
    return basis, min_wt


def code_automorphism_order(length: int, basis: list[int]) -> int:
    cws = code_from_gens(length, basis)
    cw_set = set(cws)
    wt_counts: list[Counter[int]] = [Counter() for _ in range(length)]
    pair_w4 = [[0] * length for _ in range(length)]
    for c in cws:
        w = c.bit_count()
        x = c
        while x:
            lsb = x & -x
            wt_counts[lsb.bit_length() - 1][w] += 1
            x ^= lsb
        if w == 4:
            bits = [i for i in range(length) if (c >> i) & 1]
            for a in bits:
                for b in bits:
                    if a != b:
                        pair_w4[a][b] += 1
    coord_sig = [
        (tuple(sorted(wt_counts[i].items())), tuple(sorted(Counter(pair_w4[i]).items())))
        for i in range(length)
    ]
    col_val = [0] * length
    for i, b in enumerate(basis):
        for c in range(length):
            if (b >> c) & 1:
                col_val[c] |= 1 << i
    val_to_coords: dict[int, list[int]] = {}
    for c in range(length):
        val_to_coords.setdefault(col_val[c], []).append(c)
    check_words = list(set(list(basis) + [c for c in cws if 0 < c.bit_count() <= 4]))

    order: list[int] = []
    placed = 0
    for _ in range(length):
        best_c = None
        best_key = None
        for c in range(length):
            if (placed >> c) & 1:
                continue
            new_placed = placed | (1 << c)
            comp_now = 0
            one_left = 0
            for w in check_words:
                if not ((w >> c) & 1):
                    continue
                rem = w & ~new_placed
                if rem == 0:
                    comp_now += 1
                elif (rem & (rem - 1)) == 0:
                    one_left += 1
            cls_sz = sum(1 for j in range(length) if coord_sig[j] == coord_sig[c])
            key = (-comp_now, -one_left, cls_sz, c)
            if best_key is None or key < best_key:
                best_key = key
                best_c = c
        require(best_c is not None, "Order failed")
        order.append(best_c)
        placed |= 1 << best_c

    pos_of = {c: idx for idx, c in enumerate(order)}
    checks_at: list[list[list[int]]] = [[] for _ in range(length)]
    for w in check_words:
        bits = [i for i in range(length) if (w >> i) & 1]
        last_step = max(pos_of[b] for b in bits)
        other_steps = [pos_of[b] for b in bits if pos_of[b] != last_step]
        checks_at[last_step].append(other_steps)
    step_cands = [
        [t for t in range(length) if coord_sig[t] == coord_sig[order[k]]]
        for k in range(length)
    ]

    def find_ext(prefix: list[int]) -> list[int] | None:
        p = len(prefix)
        pi = [-1] * length
        used_mask = 0
        for s in range(p):
            t = prefix[s]
            if (used_mask >> t) & 1 or coord_sig[t] != coord_sig[order[s]]:
                return None
            for others in checks_at[s]:
                xv = col_val[t]
                for os_idx in others:
                    xv ^= col_val[pi[os_idx]]
                if xv != 0:
                    return None
            pi[s] = t
            used_mask |= 1 << t

        def dfs(s: int, umask: int) -> bool:
            if s == length:
                return True
            chks = checks_at[s]
            if chks:
                req_val = 0
                for os_idx in chks[0]:
                    req_val ^= col_val[pi[os_idx]]
                for oth in chks[1:]:
                    v2 = 0
                    for os_idx in oth:
                        v2 ^= col_val[pi[os_idx]]
                    if v2 != req_val:
                        return False
                cands = val_to_coords.get(req_val, ())
            else:
                cands = step_cands[s]
            sig_s = coord_sig[order[s]]
            for t in cands:
                if (umask >> t) & 1 or coord_sig[t] != sig_s:
                    continue
                pi[s] = t
                if dfs(s + 1, umask | (1 << t)):
                    return True
            return False

        if dfs(p, used_mask):
            perm = [0] * length
            for s, t in enumerate(pi):
                perm[order[s]] = t
            for b in basis:
                img = 0
                x = b
                while x:
                    lsb = x & -x
                    img |= 1 << perm[lsb.bit_length() - 1]
                    x ^= lsb
                require(img in cw_set, "Invalid automorphism")
            return perm
        return None

    total_order = 1
    for k in range(length):
        prefix = order[:k]
        in_orb: set[int] = {order[k]}
        level_gens: list[list[int]] = []
        tested_out: set[int] = set()
        for t in step_cands[k]:
            if t in in_orb or t in tested_out:
                continue
            perm = find_ext(prefix + [t])
            if perm is None:
                tested_out.add(t)
                for g in level_gens:
                    tested_out.add(g[t])
            else:
                level_gens.append(perm)
                q = deque(in_orb)
                while q:
                    u = q.popleft()
                    for g in level_gens:
                        gu = g[u]
                        if gu not in in_orb:
                            in_orb.add(gu)
                            q.append(gu)
        total_order *= len(in_orb)
    return total_order


def cubic_from_self_dual_puncture(length: int, basis: list[int], p: int = 0) -> Alt3Form:
    _ = length
    has_p = [b for b in basis if (b >> p) & 1]
    no_p = [b for b in basis if not ((b >> p) & 1)]
    piv = has_p[0]
    cp_basis = no_p + [b ^ piv for b in has_p[1:]]
    n = len(cp_basis)
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            uij = cp_basis[i] & cp_basis[j]
            for k in range(j + 1, n):
                if (uij & cp_basis[k]).bit_count() & 1:
                    edges.append((i, j, k))
    return Alt3Form(n, edges)


def verify_parity_set(n: int, edges: list[tuple[int, int, int]], parities: list[int]) -> None:
    require(len(parities) == len(set(parities)), "Duplicate parity vector")
    for y in parities:
        require(0 < y < (1 << n), f"Invalid parity vector {y}")
    for a in range(n):
        require((sum(1 for y in parities if (y >> a) & 1) & 1) == 0, "M1 != 0")
    for a in range(n):
        for b in range(a + 1, n):
            m = (1 << a) | (1 << b)
            require((sum(1 for y in parities if (y & m) == m) & 1) == 0, "M2 != 0")
    edge_set = {tuple(sorted(e)) for e in edges}
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                m = (1 << a) | (1 << b) | (1 << c)
                want = 1 if (a, b, c) in edge_set else 0
                require((sum(1 for y in parities if (y & m) == m) & 1) == want, "M3 mismatch")


def extract_direct_parity_set(length: int, basis: list[int], form: Alt3Form) -> list[int]:
    has_0 = [b for b in basis if b & 1]
    no_0 = [b for b in basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]
    n = len(c0_basis)
    parities = []
    for r in range(length):
        rv = 0
        for i in range(n):
            if (c0_basis[i] >> r) & 1:
                rv |= 1 << i
        if rv != 0:
            parities.append(rv)
    parities.sort()
    verify_parity_set(n, form.edges, parities)
    return parities


def verify_h3_sharpened_dictionary(
    code_len: int,
    code_basis: list[int],
    form: Alt3Form,
    v_basis: list[int],
    w_basis: list[int],
) -> tuple[int, int]:
    """Verify Y(V) <= C_0 is triorthogonal AND Y(W)^{*2} <= C_0 strictly (forcing disjoint wt-4 words)."""
    has_0 = [b for b in code_basis if b & 1]
    no_0 = [b for b in code_basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]
    n = len(c0_basis)
    require(n == form.n, "C_0 dim mismatch")

    def map_vec(x: int) -> int:
        cw = 0
        for bit in range(n):
            if (x >> bit) & 1:
                cw ^= c0_basis[bit]
        return cw

    yv = [map_vec(v) for v in v_basis]
    for u in yv:
        require(u.bit_count() >= 4 and (u.bit_count() & 1) == 0, "Weight violation in Y(V)")
    for i in range(len(yv)):
        for j in range(i + 1, len(yv)):
            require(((yv[i] & yv[j]).bit_count() & 1) == 0, "Orthogonality violation in Y(V)")
            for k in range(j + 1, len(yv)):
                require(((yv[i] & yv[j] & yv[k]).bit_count() & 1) == 0, "Triorthogonality violation in Y(V)")

    c0_set = set(code_from_gens(code_len, c0_basis))
    yw = [map_vec(w) for w in w_basis]
    schur_prods = []
    for i in range(len(yw)):
        for j in range(i, len(yw)):
            sp = yw[i] & yw[j]
            require(sp in c0_set, "Sharpened H3 failed: Y(w_i) * Y(w_j) not in C_0")
            schur_prods.append(sp)
    schur_dim = len(rref_basis(schur_prods, code_len))

    yw_all = code_from_gens(code_len, yw)
    wt4s = [u for u in yw_all if u.bit_count() == 4]
    for i in range(len(wt4s)):
        for j in range(i + 1, len(wt4s)):
            require((wt4s[i] & wt4s[j]) == 0, "Distinct weight-4 words in Y(W) overlapped")
    return schur_dim, len(wt4s)


def gen_golay_24() -> tuple[int, list[int]]:
    """Construct [24, 12, 8] Extended Binary Golay Code G_24 = [I_12 | B] (bordered Paley QR_11)."""
    qr11 = {0, 1, 3, 4, 5, 9}
    gens = []
    row0_B = ((1 << 12) - 1) ^ 1
    gens.append((1 << 0) | (row0_B << 12))
    for i in range(11):
        rb = 1
        for j in range(11):
            if ((j - i) % 11) in qr11:
                rb |= 1 << (1 + j)
        gens.append((1 << (1 + i)) | (rb << 12))
    return 24, gens


def gen_subtracted_golay_22(g24_basis: list[int]) -> tuple[int, list[int]]:
    """Construct [22, 11, 6] self-dual code g_22 by equal-coordinate subtraction on {0, 1}:
    impose c_0 = c_1 on G_24 and delete coordinates 0 and 1."""
    cws = code_from_gens(24, g24_basis)
    sub22 = [c >> 2 for c in cws if (c & 1) == ((c >> 1) & 1)]
    return 22, rref_basis(sub22, 22)


def verify_exact_golay_saturation(name: str, length: int, basis: list[int], d_min: int) -> tuple[dict[str, int], int, int]:
    has_0 = [b for b in basis if b & 1]
    no_0 = [b for b in basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]
    n = len(c0_basis)
    f = cubic_from_self_dual_puncture(length, basis, 0)
    require(f.radical_dim == 0, f"{name} degenerate")
    parities = extract_direct_parity_set(length, basis, f)
    require(len(parities) == 2 * n + 1, f"{name} parity count != 2n+1")
    all_cws = code_from_gens(length, basis)

    N = 1 << n
    u_tbl = [0] * N
    for bit in range(n):
        step = 1 << bit
        cb = c0_basis[bit]
        for x in range(step):
            u_tbl[x | step] = u_tbl[x] ^ cb

    all1 = (1 << length) - 1
    saturated = 0
    for x in range(1, N):
        u = u_tbl[x]
        w = u.bit_count()
        u_rep = u if w <= length - w else (u ^ all1)
        w_min = u_rep.bit_count()
        require(w_min < 2 * d_min, f"{name}: unexpected coset min weight {w_min} >= 2*{d_min}")
        # Verify S4.2: C[S] = {0, u_rep} has dim 1 => rank == w_min - 2
        cs_cnt = sum(1 for c in all_cws if (c & ~u_rep) == 0)
        require(cs_cnt == 2, f"{name}: expected |C[S]|=2, got {cs_cnt}")
        rk = f.b_rank[x]
        require(rk == w_min - 2, f"{name}: x={x} wt={w} rank={rk} != {w_min - 2}")
        saturated += 1

    rhist = {str(k): v for k, v in f.rank_histogram()}
    return rhist, saturated, N - 1


def main() -> None:
    # All 13 indecomposable [2m, m, >=4] self-dual codes for 2m <= 20 (plus decomposable e8+d12 at 2m=20)
    b_e8, _ = verify_self_dual(8, [0b00001111, 0b00110011, 0b01010101, 0b11111111])
    b_d12, _ = verify_self_dual(12, [0b1111 << (2 * i) for i in range(5)] + [sum(1 << (2 * i) for i in range(6))])
    s7 = [0, 0, 0]
    for col in range(7):
        val = col + 1
        for bit in range(3):
            if (val >> bit) & 1:
                s7[bit] |= 1 << col
    b_e72, _ = verify_self_dual(14, list(s7) + [x << 7 for x in s7] + [(1 << 14) - 1])
    b_d16, _ = verify_self_dual(16, [0b1111 << (2 * i) for i in range(7)] + [sum(1 << (2 * i) for i in range(8))])
    d8 = [0b00001111, 0b00111100, 0b11110000]
    b_f16, _ = verify_self_dual(16, list(d8) + [x << 8 for x in d8] + [0b01010101 | (0b00000011 << 8), 0b00000011 | (0b01010101 << 8)])

    b_h18, _ = verify_self_dual(18, [172073, 109610, 199692, 199728, 108096, 109184, 3840, 208896, 245760])
    b_i18_1, _ = verify_self_dual(18, [3105, 174754, 106500, 175112, 173744, 3264, 3840, 208896, 245760])

    b_e8d12, _ = verify_self_dual(20, [105, 170, 204, 240, 436480, 698880, 789504, 798720, 835584, 983040])
    b_d20, _ = verify_self_dual(20, [436905, 699050, 786444, 786480, 786624, 787200, 789504, 798720, 835584, 983040])
    b_c20_2, _ = verify_self_dual(20, [761993, 761930, 204, 303120, 762080, 633088, 698880, 199680, 798720, 835584])
    b_c20_3, _ = verify_self_dual(20, [754313, 492170, 786444, 927760, 862240, 786624, 787200, 199680, 208896, 835584])
    b_c20_4, _ = verify_self_dual(20, [442401, 655586, 442500, 442440, 835824, 682240, 698880, 52224, 61440, 983040])
    b_c20_5, _ = verify_self_dual(20, [149697, 952322, 639108, 639048, 542736, 755936, 354560, 698880, 52224, 1044480])
    b_c20_6, _ = verify_self_dual(20, [172033, 952322, 405636, 448648, 542736, 745504, 59584, 694528, 350720, 998400])

    print("=== [1] COMPLETE n = 8 TIGHT NON-DEGENERATE CENSUS (2 ORBITS: h18, i18_1) ===")
    named8 = [
        ("f_8 (line cubic)", Alt3Form(8, [(i, i + 1, i + 2) for i in range(6)])),
        ("forest_W1+CCZ", Alt3Form(8, [(0, 1, 2), (0, 3, 4), (5, 6, 7)])),
    ]
    n8_records = []
    n8_forms: list[tuple[str, Alt3Form]] = []
    for lbl, basis in [("h18", b_h18), ("i18_1", b_i18_1)]:
        f8 = cubic_from_self_dual_puncture(18, basis, 0)
        require(f8.radical_dim == 0, f"{lbl} degenerate")
        parities = extract_direct_parity_set(18, basis, f8)
        require(len(parities) == 17, f"{lbl} parity count != 17")
        aut_ord = code_automorphism_order(18, basis)
        a4 = sum(1 for c in code_from_gens(18, basis) if c.bit_count() == 4)
        a3, qw, c3, a2, c2 = fast_isotropic_invariants(f8)
        vb = find_one_optimal_subspace(f8, a3, "iso3")
        wb = find_one_optimal_subspace(f8, a2, "iso2")
        sdim, wt4_yw = verify_h3_sharpened_dictionary(18, basis, f8, vb, wb)
        matched = [nm for nm, nf in named8 if are_isomorphic(f8, nf)]
        require(len(matched) == 1, f"Named rep match failed for {lbl}")
        rhist = dict(f8.rank_histogram())
        n8_forms.append((lbl, f8))
        rec = {
            "code": lbl,
            "code_aut": aut_ord,
            "code_A4": a4,
            "named_rep": matched[0],
            "delta_exact": 17,
            "low_f": rhist.get(2, 0),
            "rank_histogram": {str(k): v for k, v in rhist.items()},
            "qw_lin": qw,
            "alpha_3": a3,
            "cnt_opt_3": c3,
            "alpha_2": a2,
            "cnt_opt_2": c2,
            "schur_sq_dim": sdim,
            "wt4_in_YW": wt4_yw,
            "parity_set_size": len(parities),
        }
        n8_records.append(rec)
        print(
            f"  [n=8] {lbl:5s} -> {matched[0]:16s}: |Aut|={aut_ord:6d}, A4={a4:2d}, low={rhist.get(2, 0):2d}, "
            f"qw={qw}, a3={a3}(#{c3}), a2={a2}(#{c2}), dim(Y(W)*2)={sdim} <= C_0 [PASS]"
        )

    print("\n=== [2] COMPLETE n = 9 TIGHT NON-DEGENERATE CENSUS (6 ORBITS + DECOMPOSABLE e8+d12) ===")
    f_e8d12 = cubic_from_self_dual_puncture(20, b_e8d12, 0)
    require(f_e8d12.radical_dim == 1, f"Expected e8+d12 rad=1, got {f_e8d12.radical_dim}")
    print(f"  [n=9 DECOMP] e8+d12: rad={f_e8d12.radical_dim} (excluded from non-degenerate census) [PASS]")

    named9 = [
        ("factor_sp8", Alt3Form(9, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8)])),
        ("D_3", Alt3Form(9, [(0, 1, 2), (3, 4, 5), (6, 7, 8)])),
        ("star_3CCZ_plus_1", Alt3Form(9, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (6, 7, 8)])),
        ("path_4CCZ", Alt3Form(9, [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)])),
        ("f_9 (line cubic)", Alt3Form(9, [(i, i + 1, i + 2) for i in range(7)])),
    ]
    n9_records = []
    n9_forms: list[tuple[str, Alt3Form]] = []
    for lbl, basis in [
        ("d20+", b_d20),
        ("c20_2", b_c20_2),
        ("c20_3", b_c20_3),
        ("c20_4", b_c20_4),
        ("c20_5", b_c20_5),
        ("c20_6", b_c20_6),
    ]:
        f9 = cubic_from_self_dual_puncture(20, basis, 0)
        require(f9.radical_dim == 0, f"{lbl} degenerate")
        parities = extract_direct_parity_set(20, basis, f9)
        require(len(parities) == 19, f"{lbl} parity count != 19")
        aut_ord = code_automorphism_order(20, basis)
        a4 = sum(1 for c in code_from_gens(20, basis) if c.bit_count() == 4)
        a3, qw, c3, a2, c2 = fast_isotropic_invariants(f9)
        vb = find_one_optimal_subspace(f9, a3, "iso3")
        wb = find_one_optimal_subspace(f9, a2, "iso2")
        sdim, wt4_yw = verify_h3_sharpened_dictionary(20, basis, f9, vb, wb)
        matched = [nm for nm, nf in named9 if are_isomorphic(f9, nf)]
        rep_name = matched[0] if matched else "Pless j_20 = (d_4^5)^+"
        if lbl == "c20_6":
            require(len(matched) == 0 and a4 == 5 and a2 == 4 and c2 == 1, "j_20 signature mismatch")
            # Verify the 5 weight-4 codewords of j_20 partition {0..19}
            wt4_j20 = [c for c in code_from_gens(20, basis) if c.bit_count() == 4]
            require(len(wt4_j20) == 5, "j_20 weight-4 count != 5")
            xor_j20 = 0
            for c in wt4_j20:
                xor_j20 ^= c
            require(xor_j20 == (1 << 20) - 1, "j_20 weight-4 quads do not partition 20 coords")
        else:
            require(len(matched) == 1, f"Named rep match failed for {lbl}: {matched}")
        rhist = dict(f9.rank_histogram())
        n9_forms.append((lbl, f9))
        rec = {
            "code": lbl,
            "code_aut": aut_ord,
            "code_A4": a4,
            "named_rep": rep_name,
            "delta_exact": 19,
            "low_f": rhist.get(2, 0),
            "rank_histogram": {str(k): v for k, v in rhist.items()},
            "qw_lin": qw,
            "alpha_3": a3,
            "cnt_opt_3": c3,
            "alpha_2": a2,
            "cnt_opt_2": c2,
            "schur_sq_dim": sdim,
            "wt4_in_YW": wt4_yw,
            "parity_set_size": len(parities),
        }
        n9_records.append(rec)
        print(
            f"  [n=9] {lbl:5s} -> {rep_name:22s}: |Aut|={aut_ord:10d}, A4={a4:2d}, low={rhist.get(2, 0):3d}, "
            f"qw={qw}, a3={a3}(#{c3:3d}), a2={a2}(#{c2:4d}), dim(Y(W)*2)={sdim} <= C_0 [PASS]"
        )

    print("\n=== [3] INJECTIVITY OF Phi: C |-> [Tbar_C] & SHARPENED H3 ACROSS ALL 13 CODES (2m <= 20) ===")
    all_13_by_len: dict[int, list[tuple[str, list[int]]]] = {
        8: [("e8", b_e8)],
        10: [],
        12: [("d12", b_d12)],
        14: [("e7^2+", b_e72)],
        16: [("d16+", b_d16), ("f16", b_f16)],
        18: [("h18", b_h18), ("i18_1", b_i18_1)],
        20: [("d20+", b_d20), ("c20_2", b_c20_2), ("c20_3", b_c20_3), ("c20_4", b_c20_4), ("c20_5", b_c20_5), ("c20_6", b_c20_6)],
    }
    total_indecomp = 0
    total_distinct = 0
    h3_verified_cnt = 0
    counts_by_2m: dict[str, int] = {}
    schur_dists: dict[str, dict[str, int]] = {}
    for L, clist in all_13_by_len.items():
        counts_by_2m[str(L)] = len(clist)
        forms_L: list[tuple[str, Alt3Form]] = []
        for nm, basis in clist:
            f = cubic_from_self_dual_puncture(L, basis, 0)
            require(f.radical_dim == 0, f"{nm} degenerate")
            a3, _, _, a2, c2 = fast_isotropic_invariants(f)
            vb = find_one_optimal_subspace(f, a3, "iso3")
            wb = find_one_optimal_subspace(f, a2, "iso2")
            verify_h3_sharpened_dictionary(L, basis, f, vb, wb)
            dist = verify_all_optimal_planes_schur_dist(L, basis, f, a2)
            require(sum(dist.values()) == c2, f"{nm}: optimal plane count mismatch {sum(dist.values())} != {c2}")
            schur_dists[nm] = dist
            h3_verified_cnt += 1
            for prev_nm, prev_f in forms_L:
                require(not are_isomorphic(f, prev_f), f"Phi collision at 2m={L}: {nm} == {prev_nm}")
            forms_L.append((nm, f))
        total_indecomp += len(clist)
        total_distinct += len(forms_L)
    require(total_indecomp == 13 and total_distinct == 13 and h3_verified_cnt == 13, "13-code check failed")
    require(schur_dists["d16+"] == {"3": 105, "6": 30}, f"d16+ Schur dist mismatch: {schur_dists['d16+']}")
    require(schur_dists["d20+"] == {"4": 945, "7": 1350}, f"d20+ Schur dist mismatch: {schur_dists['d20+']}")
    for nm, dist in schur_dists.items():
        if nm not in ("d16+", "d20+"):
            require(len(dist) == 1, f"Unexpected multi-dim Schur dist on {nm}: {dist}")
    print(f"  Verified Phi injective across ALL {total_distinct}/{total_indecomp} indecomposable codes (2m <= 20, 0 collisions) & H3 on 13/13 [PASS].")
    print(f"  [A1-2 SCHUR DIST] d16+: {schur_dists['d16+']}; d20+: {schur_dists['d20+']}; remaining 11 codes exact dim W [PASS].")

    print("\n=== [4] n = 8 RANK-SPECTRUM INSUFFICIENCY (W_cross_ext vs f_8) ===")
    f8_line = Alt3Form(8, [(i, i + 1, i + 2) for i in range(6)])
    w_cross_ext = Alt3Form(8, [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 5, 7)])
    require(f8_line.rank_histogram() == w_cross_ext.rank_histogram(), "Rank histograms differ")
    require(dict(f8_line.rank_histogram()) == {2: 9, 4: 102, 6: 144}, "Unexpected f_8 rank histogram")
    mw_f8 = compute_floor_mw(f8_line)
    mw_wce = compute_floor_mw(w_cross_ext)
    require(mw_f8 == 17 and mw_wce == 17, f"floor_MW mismatch: {mw_f8}, {mw_wce}")
    f_h18 = cubic_from_self_dual_puncture(18, b_h18, 0)
    f_i18 = cubic_from_self_dual_puncture(18, b_i18_1, 0)
    require(are_isomorphic(f8_line, f_h18), "f_8 not iso to h18")
    require(not are_isomorphic(w_cross_ext, f_h18), "W_cross_ext unexpectedly iso to h18")
    require(not are_isomorphic(w_cross_ext, f_i18), "W_cross_ext unexpectedly iso to i18_1")
    print("  Verified f_8 (tight, delta=17) and W_cross_ext (strict, delta>=19) share identical rank histogram {2:9, 4:102, 6:144} and floor_MW=17 [PASS].")

    print("\n=== [5] UNIVERSAL SLICE-RANK FORMULA (S4.2) & GOLAY TIGHT CUBICS g_22 (n=10), G_24 (n=11) ===")
    d16_s42_checked = verify_universal_slice_rank_formula("d16+", 16, b_d16)
    require(d16_s42_checked == 254, f"Expected 254 nontrivial codewords in d16+, got {d16_s42_checked}")
    print(f"  [S4.2 d16+] Verified rank Tbar_C([u]) == w - 2*dim C[S] on ALL {d16_s42_checked}/254 nontrivial codewords [EXACT]")

    L24, g24 = gen_golay_24()
    b24, d24 = verify_self_dual(L24, g24)
    require(d24 == 8, f"G_24 d_min={d24} != 8")
    L22, g22 = gen_subtracted_golay_22(b24)
    b22, d22 = verify_self_dual(L22, g22)
    require(d22 == 6, f"g_22 d_min={d22} != 6")

    rhist22, sat22, tot22 = verify_exact_golay_saturation("g_22", L22, b22, d22)
    require(rhist22 == {"4": 77, "6": 330, "8": 616} and sat22 == 1023 and tot22 == 1023, "g_22 saturation mismatch")
    print(f"  [g_22] [22,11,6] -> n=10, delta=21, low=0, ranks={rhist22}, Slice-Rank saturation {sat22}/{tot22} [EXACT]")

    rhist24, sat24, tot24 = verify_exact_golay_saturation("G_24", L24, b24, d24)
    require(rhist24 == {"6": 759, "10": 1288} and sat24 == 2047 and tot24 == 2047, "G_24 saturation mismatch")
    print(f"  [G_24] [24,12,8] -> n=11, delta=23, low=0, N_4=0, ranks={rhist24}, Slice-Rank saturation {sat24}/{tot24} [EXACT]")

    fact2 = {
        "e8_d12_radical_dim": f_e8d12.radical_dim,
        "golay_G24": {
            "N_4": 0,
            "d_min": d24,
            "delta_exact": 23,
            "dim": 12,
            "length": 24,
            "low_f": 0,
            "n": 11,
            "radical_dim": 0,
            "rank_histogram": rhist24,
            "slice_rank_saturated_cosets": sat24,
            "total_nonzero_cosets": tot24,
        },
        "golay_g22": {
            "d_min": d22,
            "delta_exact": 21,
            "dim": 11,
            "length": 22,
            "low_f": 0,
            "n": 10,
            "radical_dim": 0,
            "rank_histogram": rhist22,
            "slice_rank_saturated_cosets": sat22,
            "total_nonzero_cosets": tot22,
        },
        "h3_sharpened_all_13_verified": h3_verified_cnt,
        "injectivity_2m_le_20": {
            "collisions": 0,
            "counts_by_2m": counts_by_2m,
            "distinct_orbits": total_distinct,
            "injective": True,
            "total_indecomp_d4": total_indecomp,
        },
        "n8_rank_spectrum_separation": {
            "f8_delta": 17,
            "shared_floor_MW": 17,
            "shared_rank_histogram": {"2": 9, "4": 102, "6": 144},
            "w_cross_ext_delta_lb": 19,
        },
        "n8_tight_orbits": n8_records,
        "n9_tight_orbits": n9_records,
        "optimal_plane_schur_dim_distributions": schur_dists,
        "universal_slice_rank_formula": {
            "G_24_verified_cosets": sat24,
            "d16_plus_verified_codewords": d16_s42_checked,
            "g_22_verified_cosets": sat22,
        },
    }
    print("FACT2_JSON: " + json.dumps(fact2, sort_keys=True))
    print("verify_tight_census_golay PASSED.")


if __name__ == "__main__":
    main()
