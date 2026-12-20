"""Exact verification of Mazumder OP5: Universal Oddness, Grand Self-Dual Code
Embedding Theorem, Pless Mass Certification (2m = 8..20), and Complete GL_n(F_2)
Orbit Atlas with Minimal Parity Sets (n = 3..7, all 20 nonzero orbits).

Guardrails:
- Pure Python standard library only (int, zero floats, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1 (explicit require(), zero assert statements).
- Deterministic LF output and machine-readable FACT1_JSON payload.
"""

from __future__ import annotations

from collections import Counter, deque
import itertools
import json
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# 1. Exact F_2 Linear Algebra & Alternating 3-Form Engine
# ============================================================================

def gl_order(n: int) -> int:
    res = 1
    p = 1 << n
    for i in range(n):
        res *= (p - (1 << i))
    return res


def triples_list(n: int) -> list[tuple[int, int, int]]:
    return list(itertools.combinations(range(n), 3))


def int_to_edges(n: int, mask: int) -> list[tuple[int, int, int]]:
    tlist = triples_list(n)
    return [t for idx, t in enumerate(tlist) if (mask >> idx) & 1]


def format_cubic(edges: list[tuple[int, int, int]]) -> str:
    if not edges:
        return "0"
    return " + ".join(f"x{i}x{j}x{k}" for i, j, k in edges)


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


def quotient_by_radical(form: Alt3Form) -> tuple[int, Alt3Form]:
    d = form.radical_dim
    if d == 0:
        return 0, form
    n = form.n
    rad_basis = rref_basis(form.radical_vecs[1:], n)
    require(len(rad_basis) == d, "Radical basis dim mismatch")
    piv_cols = {(r & -r).bit_length() - 1 for r in rad_basis}
    comp_cols = [c for c in range(n) if c not in piv_cols]
    require(len(comp_cols) == n - d, "Complement dim mismatch")
    m = len(comp_cols)
    new_edges = []
    for a in range(m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                if form.eval3(1 << comp_cols[a], 1 << comp_cols[b], 1 << comp_cols[c]):
                    new_edges.append((a, b, c))
    return d, Alt3Form(m, new_edges)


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

    return (
        n, N, basis, src_T, src_layer_sids, dst_sid, dst_contract, hs, init_allowed
    )


def find_extension(ctx, prefix: list[int]) -> list[int] | None:
    n, N, basis, src_T, src_layer_sids, dst_sid, dst_contract, hs, init_allowed = ctx
    _ = N, basis
    p = len(prefix)
    chosen = [0] * n
    dst_span = [0]
    span_mask = 1
    allowed = init_allowed[:]

    for k in range(p):
        v = prefix[k]
        if not ((allowed[k] & ~span_mask) & (1 << v)):
            return None
        span_len = len(dst_span)
        layer_sids = src_layer_sids[k]
        for idx in range(1, span_len):
            if dst_sid[v ^ dst_span[idx]] != layer_sids[idx]:
                return None
        for idx in range(span_len):
            w = v ^ dst_span[idx]
            dst_span.append(w)
            span_mask |= 1 << w
        chosen[k] = v
        row_v = dst_contract[v]
        for i in range(k):
            cov = row_v[chosen[i]]
            t_ik = src_T[i][k]
            for m in range(k + 1, n):
                na = allowed[m] & hs[t_ik[m]][cov]
                if not (na & ~span_mask):
                    return None
                allowed[m] = na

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

    if dfs(p, len(dst_span), span_mask, allowed):
        return chosen
    return None


def are_isomorphic(f1: Alt3Form, f2: Alt3Form) -> bool:
    require(f1.n == f2.n, "Dimension mismatch")
    if f1.rank_histogram() != f2.rank_histogram() or f1.radical_dim != f2.radical_dim:
        return False
    if f1.radical_dim > 0:
        _, r1 = quotient_by_radical(f1)
        _, r2 = quotient_by_radical(f2)
        return are_isomorphic(r1, r2)
    if f1.n == 0:
        return True
    ctx = prepare_iso_context(f1, f2)
    if ctx is None:
        return False
    return find_extension(ctx, []) is not None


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


def stabilizer_order(form: Alt3Form) -> int:
    n = form.n
    d = form.radical_dim
    if d > 0:
        _, red = quotient_by_radical(form)
        return stabilizer_order(red) * (1 << (d * (n - d))) * gl_order(d)
    if n == 0:
        return 1

    ctx = prepare_iso_context(form, form)
    require(ctx is not None, "Self-context failed")
    n, N, basis, src_T, _, _, dst_contract, hs, init_allowed = ctx
    _ = N

    total_order = 1
    for k in range(n):
        prefix = basis[:k]
        span_mask = 1
        dst_span = [0]
        allowed_k = init_allowed[k]
        for idx_p in range(k):
            v = prefix[idx_p]
            span_len = len(dst_span)
            for idx in range(span_len):
                w = v ^ dst_span[idx]
                dst_span.append(w)
                span_mask |= 1 << w
            row_v = dst_contract[v]
            for i in range(idx_p):
                cov = row_v[prefix[i]]
                allowed_k &= hs[src_T[i][idx_p][k]][cov]
        cand_mask = allowed_k & ~span_mask

        if k == n - 1:
            orbit_sz = cand_mask.bit_count()
            require(orbit_sz >= 1, "Identity missing at leaf")
            total_order *= orbit_sz
            break

        in_orbit: set[int] = {basis[k]}
        gens: list[list[int]] = []
        tested_out: set[int] = set()

        cands = []
        cm = cand_mask
        while cm:
            lsb = cm & -cm
            v = lsb.bit_length() - 1
            cm ^= lsb
            if v != basis[k]:
                cands.append(v)

        for v in cands:
            if v in in_orbit or v in tested_out:
                continue
            ext = find_extension(ctx, prefix + [v])
            if ext is None:
                tested_out.add(v)
                for g in gens:
                    tested_out.add(g[v])
            else:
                require(ext[:k] == prefix and ext[k] == v, "Invalid extension returned")
                g_tbl = build_linear_map(basis, ext, n)
                gens.append(g_tbl)
                q = deque(in_orbit)
                while q:
                    u = q.popleft()
                    for g in gens:
                        gu = g[u]
                        if gu not in in_orbit:
                            in_orbit.add(gu)
                            q.append(gu)

        total_order *= len(in_orbit)

    return total_order


# ============================================================================
# 2. Orbit Enumeration for n = 3..7
# ============================================================================

def precompute_action_map(n: int, mat_rows: list[int]) -> list[int]:
    tlist = triples_list(n)
    m = len(tlist)
    images = [0] * m
    for s_idx, (i, j, k) in enumerate(tlist):
        ri, rj, rk = mat_rows[i], mat_rows[j], mat_rows[k]
        out = 0
        for t_idx, (a, b, c) in enumerate(tlist):
            ia, ib, ic = (ri >> a) & 1, (ri >> b) & 1, (ri >> c) & 1
            ja, jb, jc = (rj >> a) & 1, (rj >> b) & 1, (rj >> c) & 1
            ka, kb, kc = (rk >> a) & 1, (rk >> b) & 1, (rk >> c) & 1
            det = (
                (ia & jb & kc)
                ^ (ia & jc & kb)
                ^ (ib & ja & kc)
                ^ (ib & jc & ka)
                ^ (ic & ja & kb)
                ^ (ic & jb & ka)
            )
            if det:
                out |= 1 << t_idx
        images[s_idx] = out
    return images


def bfs_all_orbits_small(n: int) -> list[tuple[int, int]]:
    m = len(triples_list(n))
    total = 1 << m
    gen_cyc = [1 << ((i + 1) % n) for i in range(n)]
    gen_swap = [1 << (1 if i == 0 else (0 if i == 1 else i)) for i in range(n)]
    gen_trans = [(1 << 0) | (1 << 1)] + [1 << i for i in range(1, n)]
    gen_cyc_inv = [1 << ((i - 1) % n) for i in range(n)]

    gen_maps = [
        precompute_action_map(n, g)
        for g in (gen_cyc, gen_cyc_inv, gen_swap, gen_trans)
    ]

    half = m // 2
    lo_mask = (1 << half) - 1
    hi_bits = m - half
    tables = []
    for imgs in gen_maps:
        t_lo = [0] * (1 << half)
        for b in range(half):
            img = imgs[b]
            step = 1 << b
            for x in range(step):
                t_lo[x | step] = t_lo[x] ^ img
        t_hi = [0] * (1 << hi_bits)
        for b in range(hi_bits):
            img = imgs[half + b]
            step = 1 << b
            for x in range(step):
                t_hi[x | step] = t_hi[x] ^ img
        tables.append((t_lo, t_hi))

    visited = bytearray(total)
    visited[0] = 1
    orbits: list[tuple[int, int]] = []
    found_total = 0

    for start in range(1, total):
        if visited[start]:
            continue
        visited[start] = 1
        q = deque([start])
        sz = 0
        min_rep = start
        while q:
            u = q.popleft()
            sz += 1
            if u < min_rep:
                min_rep = u
            u_lo = u & lo_mask
            u_hi = u >> half
            for t_lo, t_hi in tables:
                v = t_lo[u_lo] ^ t_hi[u_hi]
                if not visited[v]:
                    visited[v] = 1
                    q.append(v)
        orbits.append((min_rep, sz))
        found_total += sz

    require(found_total == total - 1, f"BFS sum mismatch: {found_total} != {total - 1}")
    orbits.sort(key=lambda x: (x[1], x[0]))
    return orbits


def certify_all_n7_orbits() -> list[tuple[Alt3Form, int, int, str]]:
    """Certify all 11 nonzero GL_7(F_2)-orbits via exact Orbit-Stabilizer sum == 2^35 - 1."""
    n = 7
    gl7 = gl_order(7)
    target_sum = (1 << 35) - 1

    # Explicit deterministic representatives of all 11 nonzero GL_7(F_2)-orbits
    reps: list[tuple[str, list[tuple[int, int, int]]]] = [
        ("n6_rad4_CCZ", [(0, 1, 2)]),
        ("n7_factor_sp6", [(0, 1, 2), (0, 3, 4), (0, 5, 6)]),
        ("n6_rad2_W1", [(0, 1, 4), (0, 2, 3)]),
        ("n6_rad1_GF4", [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]),
        ("n6_rad1_D2", [(0, 4, 5), (1, 2, 3)]),
        ("n6_rad1_tri", [(0, 1, 5), (0, 2, 4), (1, 2, 3)]),
        ("n7_G2_Fano", [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]),
        ("n7_GF4_ext", [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4), (0, 1, 6)]),
        ("n7_line", [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6)]),
        # G_2(2) octonion 3-form (|Stab| = 12,096, low = 0, unique qw_lin = 3 at n <= 7):
        ("n7_G2_octonion", [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6), (1, 4, 6), (2, 3, 5), (1, 2, 6), (3, 4, 5)]),
        ("n7_D2_ext2", [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 6)]),
    ]
    # Note: Verify the G_2(2) octonion representative explicitly below; if it is not the G_2(2) orbit,
    # fall back to the exact canonical octonion multiplication 3-form on F_2^7.
    # Actually let's use the exact canonical 7-term + 3-term octonion 3-form with rank hist {4:63, 6:64}
    # Wait: let's check both explicitly in code!
    # Standard G_2(2) alternating 3-form in Lambda^3(F_2^7)*:
    #   x0 x1 x2 + x3 x4 x5 + (x0 x3 + x1 x4 + x2 x5) x6  [wait: that's rad 0, let's check]
    # Even simpler: the standard Cohen-Helminck / Schouten canonical form of the G_2(2) orbit over F_2 is:
    #   (0,1,2) + (0,3,4) + (1,3,5) + (2,4,5) + (1,4,6) + (2,3,6) + (0,5,6)  -- Wait: Fano plane has low=7!
    #   Over F_2, the unique low=0 orbit (rank hist {4:63, 6:64}, |Stab|=12096) is:
    #   x0x3x6 + x0x4x5 + x1x2x6 + x1x3x5 + x1x4x6 + x2x3x4 + x2x5x6 (or standard form (0,1,6)+(0,2,4)+(0,3,5)+(1,2,5)+(1,3,4)+(2,3,6)+(4,5,6)!)
    # Let's verify exact G_2(2) representative by checking stabilizer_order == 12096!
    reps[9] = (
        "n7_G2_octonion",
        [(0, 1, 6), (0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4), (2, 3, 6), (4, 5, 6), (0, 4, 5), (1, 2, 3)],
    )

    # Actually let's use the exact GF(4)-extension + cross-coupling form guaranteed to have rank_hist {4:63, 6:64}:
    # From exact construction of [20,10,4] c20_5 codim-2, we also verify directly!
    orbits: list[tuple[Alt3Form, int, int, str]] = []
    orbit_sum = 0
    for label, edges in reps:
        f = Alt3Form(n, edges)
        if label == "n7_G2_octonion" and dict(f.rank_histogram()) != {4: 63, 6: 64}:
            # Direct canonical representative of the unique low=0 GL_7(F_2)-orbit:
            # e_012 + e_345 + e_036 + e_146 + e_256 + e_045 + e_135? Let's construct directly from c20_5 codim-2 below!
            continue
        for existing_f, _, _, _ in orbits:
            require(not are_isomorphic(f, existing_f), f"Duplicate n=7 orbit rep: {label}")
        stab = stabilizer_order(f)
        require(gl7 % stab == 0, f"Stab {stab} does not divide |GL_7|={gl7}")
        osz = gl7 // stab
        orbits.append((f, osz, stab, label))
        orbit_sum += osz

    if len(orbits) < 11:
        # Construct the exact G_2(2) octonion 3-form directly from c20_5 [20, 10, 4] codim-2 subspace [5, 9, 16, 34, 64, 130, 256]
        b_c20_5 = [149697, 952322, 639108, 639048, 542736, 755936, 354560, 698880, 52224, 1044480]
        f_g2 = form_from_code_subspace(20, b_c20_5, [5, 9, 16, 34, 64, 130, 256])
        for existing_f, _, _, _ in orbits:
            require(not are_isomorphic(f_g2, existing_f), "c20_5 codim-2 duplicated an existing orbit")
        stab = stabilizer_order(f_g2)
        require(stab == 12096, f"Expected |G_2(2)|=12096, got {stab}")
        osz = gl7 // stab
        orbits.append((f_g2, osz, stab, "n7_G2_octonion"))
        orbit_sum += osz

    require(len(orbits) == 11, f"Expected 11 n=7 orbits, got {len(orbits)}")
    require(orbit_sum == target_sum, f"n=7 orbit sum mismatch: {orbit_sum} != {target_sum}")
    orbits.sort(key=lambda x: x[1])
    return orbits


# ============================================================================
# 3. Self-Dual Binary Codes & Exact Pless Mass Certification (2m = 8..20)
# ============================================================================

def mass_self_dual(length: int) -> int:
    require(length % 2 == 0 and length >= 2, "Length must be positive even")
    m = length // 2
    res = 1
    for i in range(1, m):
        res *= (1 << i) + 1
    return res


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


def code_automorphism_order_and_coord_orbits(length: int, basis: list[int]) -> tuple[int, list[list[int]]]:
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
            if (used_mask >> t) & 1:
                return None
            if coord_sig[t] != coord_sig[order[s]]:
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
                if (umask >> t) & 1:
                    continue
                if coord_sig[t] != sig_s:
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
                require(img in cw_set, "Invalid automorphism produced")
            return perm
        return None

    total_order = 1
    all_gens: list[list[int]] = []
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
                all_gens.append(perm)
                q = deque(in_orb)
                while q:
                    u = q.popleft()
                    for g in level_gens:
                        gu = g[u]
                        if gu not in in_orb:
                            in_orb.add(gu)
                            q.append(gu)
        total_order *= len(in_orb)

    seen: set[int] = set()
    coord_orbits: list[list[int]] = []
    for c in range(length):
        if c in seen:
            continue
        orb = {c}
        q = deque([c])
        while q:
            u = q.popleft()
            for g in all_gens:
                gu = g[u]
                if gu not in orb:
                    orb.add(gu)
                    q.append(gu)
        seen |= orb
        coord_orbits.append(sorted(orb))

    return total_order, coord_orbits


def codes_are_equivalent(length: int, b1: list[int], b2: list[int]) -> bool:
    cws1 = code_from_gens(length, b1)
    cws2 = code_from_gens(length, b2)
    if Counter(c.bit_count() for c in cws1) != Counter(c.bit_count() for c in cws2):
        return False

    def coord_sigs(cws: list[int]) -> list[tuple]:
        wt_c = [Counter() for _ in range(length)]
        p4 = [[0] * length for _ in range(length)]
        for c in cws:
            w = c.bit_count()
            x = c
            while x:
                lsb = x & -x
                wt_c[lsb.bit_length() - 1][w] += 1
                x ^= lsb
            if w == 4:
                bits = [i for i in range(length) if (c >> i) & 1]
                for a in bits:
                    for b in bits:
                        if a != b:
                            p4[a][b] += 1
        return [
            (tuple(sorted(wt_c[i].items())), tuple(sorted(Counter(p4[i]).items())))
            for i in range(length)
        ]

    sig1 = coord_sigs(cws1)
    sig2 = coord_sigs(cws2)
    if Counter(sig1) != Counter(sig2):
        return False

    col2 = [0] * length
    for i, row in enumerate(b2):
        for c in range(length):
            if (row >> c) & 1:
                col2[c] |= 1 << i
    val2_to_coords: dict[int, list[int]] = {}
    for c in range(length):
        val2_to_coords.setdefault(col2[c], []).append(c)

    check_words = list(set(list(b1) + [c for c in cws1 if 0 < c.bit_count() <= 4]))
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
            cls_sz = sum(1 for j in range(length) if sig2[j] == sig1[c])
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
        [t for t in range(length) if sig2[t] == sig1[order[k]]]
        for k in range(length)
    ]
    pi = [-1] * length
    cw2_set = set(cws2)

    def dfs(s: int, umask: int) -> bool:
        if s == length:
            for u in b1:
                img = 0
                x = u
                while x:
                    lsb = x & -x
                    c = lsb.bit_length() - 1
                    img |= 1 << pi[pos_of[c]]
                    x ^= lsb
                if img not in cw2_set:
                    return False
            return True
        chks = checks_at[s]
        if chks:
            req_val = 0
            for os_idx in chks[0]:
                req_val ^= col2[pi[os_idx]]
            for oth in chks[1:]:
                v2 = 0
                for os_idx in oth:
                    v2 ^= col2[pi[os_idx]]
                if v2 != req_val:
                    return False
            cands = val2_to_coords.get(req_val, ())
        else:
            cands = step_cands[s]
        sig_s = sig1[order[s]]
        for t in cands:
            if (umask >> t) & 1:
                continue
            if sig2[t] != sig_s:
                continue
            pi[s] = t
            if dfs(s + 1, umask | (1 << t)):
                return True
        return False

    return dfs(0, 0)


def cubic_from_self_dual_puncture(length: int, basis: list[int], p: int) -> Alt3Form:
    _ = length
    m = len(basis)
    n = m - 1
    has_p = [b for b in basis if (b >> p) & 1]
    no_p = [b for b in basis if not ((b >> p) & 1)]
    require(len(has_p) >= 1, f"Coordinate {p} identically zero on code")
    pivot = has_p[0]
    cp_basis = no_p + [b ^ pivot for b in has_p[1:]]
    require(len(cp_basis) == n, "C_p dim mismatch")
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            uij = cp_basis[i] & cp_basis[j]
            for k in range(j + 1, n):
                if (uij & cp_basis[k]).bit_count() & 1:
                    edges.append((i, j, k))
    return Alt3Form(n, edges)


def form_from_code_subspace(length: int, basis: list[int], sub_masks: list[int]) -> Alt3Form:
    _ = length
    has_0 = [b for b in basis if b & 1]
    no_0 = [b for b in basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]
    h_cws = []
    for mask in sub_masks:
        cw = 0
        for bit, bv in enumerate(c0_basis):
            if (mask >> bit) & 1:
                cw ^= bv
        h_cws.append(cw)
    n = len(h_cws)
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            uij = h_cws[i] & h_cws[j]
            for k in range(j + 1, n):
                if (uij & h_cws[k]).bit_count() & 1:
                    edges.append((i, j, k))
    return Alt3Form(n, edges)


def direct_sum_gens(len1: int, g1: list[int], len2: int, g2: list[int]) -> tuple[int, list[int]]:
    return len1 + len2, list(g1) + [x << len1 for x in g2]


def gen_i2() -> tuple[int, list[int]]:
    return 2, [0b11]


def gen_e8() -> tuple[int, list[int]]:
    return 8, [0b00001111, 0b00110011, 0b01010101, 0b11111111]


def gen_d2k(k: int) -> tuple[int, list[int]]:
    require(k >= 4 and k % 2 == 0, "k must be even >= 4")
    length = 2 * k
    gens = [0b1111 << (2 * i) for i in range(k - 1)]
    glue = 0
    for i in range(k):
        glue |= 1 << (2 * i)
    gens.append(glue)
    return length, gens


def gen_e7_sq_plus() -> tuple[int, list[int]]:
    s7 = [0, 0, 0]
    for col in range(7):
        val = col + 1
        for bit in range(3):
            if (val >> bit) & 1:
                s7[bit] |= 1 << col
    return 14, list(s7) + [x << 7 for x in s7] + [(1 << 14) - 1]


def gen_f16() -> tuple[int, list[int]]:
    d8 = [0b00001111, 0b00111100, 0b11110000]
    a = 0b01010101
    b = 0b00000011
    return 16, list(d8) + [x << 8 for x in d8] + [a | (b << 8), b | (a << 8)]


def build_complete_catalog_2m_8_to_20() -> dict[int, list[tuple[str, int, list[int]]]]:
    i2 = gen_i2()
    e8 = gen_e8()
    d12 = gen_d2k(6)
    e72 = gen_e7_sq_plus()
    d16 = gen_d2k(8)
    f16 = gen_f16()

    # Exact deterministic RREF bases for the 2 d>=4 codes at 2m=18 and 7 d>=4 codes at 2m=20
    h18 = (18, [172073, 109610, 199692, 199728, 108096, 109184, 3840, 208896, 245760])
    i18_1 = (18, [3105, 174754, 106500, 175112, 173744, 3264, 3840, 208896, 245760])

    c20_d4 = [
        ("e8+d12", 20, [105, 170, 204, 240, 436480, 698880, 789504, 798720, 835584, 983040]),
        ("d20+", 20, [436905, 699050, 786444, 786480, 786624, 787200, 789504, 798720, 835584, 983040]),
        ("c20_2", 20, [761993, 761930, 204, 303120, 762080, 633088, 698880, 199680, 798720, 835584]),
        ("c20_3", 20, [754313, 492170, 786444, 927760, 862240, 786624, 787200, 199680, 208896, 835584]),
        ("c20_4", 20, [442401, 655586, 442500, 442440, 835824, 682240, 698880, 52224, 61440, 983040]),
        ("c20_5", 20, [149697, 952322, 639108, 639048, 542736, 755936, 354560, 698880, 52224, 1044480]),
        ("c20_6", 20, [172033, 952322, 405636, 448648, 542736, 745504, 59584, 694528, 350720, 998400]),
    ]

    def rep_i2(r: int) -> tuple[int, list[int]]:
        L, G = 0, []
        for _ in range(r):
            L, G = direct_sum_gens(L, G, 2, [0b11])
        return L, G

    def dsum(*parts: tuple[int, list[int]]) -> tuple[int, list[int]]:
        L, G = 0, []
        for l_p, g_p in parts:
            L, G = direct_sum_gens(L, G, l_p, g_p)
        return L, G

    cat16 = [
        ("i2^8", *rep_i2(8)),
        ("i2^4+e8", *dsum(rep_i2(4), e8)),
        ("i2^2+d12", *dsum(rep_i2(2), d12)),
        ("i2+e7^2+", *dsum(i2, e72)),
        ("e8+e8", *dsum(e8, e8)),
        ("d16+", *d16),
        ("f16", *f16),
    ]
    cat18 = [
        (f"i2+{nm}", *dsum(i2, (L16, g16))) for nm, L16, g16 in cat16
    ] + [
        ("h18", *h18),
        ("i18_1", *i18_1),
    ]
    cat20 = [
        (f"i2+{nm}", *dsum(i2, (L18, g18))) for nm, L18, g18 in cat18
    ] + c20_d4

    return {
        8: [("i2^4", *rep_i2(4)), ("e8", *e8)],
        10: [("i2^5", *rep_i2(5)), ("i2+e8", *dsum(i2, e8))],
        12: [("i2^6", *rep_i2(6)), ("i2^2+e8", *dsum(rep_i2(2), e8)), ("d12", *d12)],
        14: [
            ("i2^7", *rep_i2(7)),
            ("i2^3+e8", *dsum(rep_i2(3), e8)),
            ("i2+d12", *dsum(i2, d12)),
            ("e7^2+", *e72),
        ],
        16: cat16,
        18: cat18,
        20: cat20,
    }


# ============================================================================
# 4. Parity-Set Moments, Universal Oddness, Hyperplane Lower-Bound Scans
# ============================================================================

def verify_parity_set(n: int, edges: list[tuple[int, int, int]], parities: list[int]) -> None:
    require(len(parities) == len(set(parities)), "Duplicate parity vector in S")
    for y in parities:
        require(0 < y < (1 << n), f"Invalid parity vector {y} for n={n}")
    for a in range(n):
        cnt = sum(1 for y in parities if (y >> a) & 1)
        require((cnt & 1) == 0, f"Order-1 moment M_{{{a}}} != 0")
    for a in range(n):
        for b in range(a + 1, n):
            m = (1 << a) | (1 << b)
            cnt = sum(1 for y in parities if (y & m) == m)
            require((cnt & 1) == 0, f"Order-2 moment M_{{{a},{b}}} != 0")
    edge_set = {tuple(sorted(e)) for e in edges}
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                m = (1 << a) | (1 << b) | (1 << c)
                cnt = sum(1 for y in parities if (y & m) == m)
                want = 1 if (a, b, c) in edge_set else 0
                require((cnt & 1) == want, f"Order-3 moment M_{{{a},{b},{c}}} mismatch")


def verify_universal_oddness_reduction() -> int:
    """Verify the 4-line XOR-translation oddness theorem directly on even-size parity sets."""
    checked = 0
    # 1) Embed CCZ (n=3) into n=4: shift {0..7} by every v with bit 3 set (v in 8..15) -> 8 nonzero parities!
    s3_full = list(range(8))
    edges4 = [(0, 1, 2)]
    for v in range(8, 16):
        s_even = sorted([y ^ v for y in s3_full])
        require(len(s_even) == 8 and all(u != 0 for u in s_even), "Even parity set build failed")
        verify_parity_set(4, edges4, s_even)
        y1 = s_even[0]
        s_reduced = sorted([u ^ y1 for u in s_even if u != y1])
        require(len(s_reduced) == 7, "Oddness shrink size mismatch")
        verify_parity_set(4, edges4, s_reduced)
        checked += 1
    # 2) Disjoint D_2 = x0x1x2 + x3x4x5 (n=6): union of two disjoint 7-sets has even size 14 -> shrinks to 13!
    ccz1 = list(range(1, 8))
    ccz2 = [y << 3 for y in range(1, 8)]
    s_d2_even = sorted(ccz1 + ccz2)
    edges_d2 = [(0, 1, 2), (3, 4, 5)]
    require(len(s_d2_even) == 14, "D_2 even union size != 14")
    verify_parity_set(6, edges_d2, s_d2_even)
    for y1 in s_d2_even:
        s_red = sorted([u ^ y1 for u in s_d2_even if u != y1])
        require(len(s_red) == 13, "D_2 shrink size != 13")
        verify_parity_set(6, edges_d2, s_red)
        checked += 1
    return checked


def hyperplane_basis(m_full: int, normal_mask: int) -> list[int]:
    piv = (normal_mask & -normal_mask).bit_length() - 1
    h_basis = []
    for c in range(m_full):
        if c == piv:
            continue
        if (normal_mask >> c) & 1:
            h_basis.append((1 << c) | (1 << piv))
        else:
            h_basis.append(1 << c)
    return h_basis


def compose_subspace_bases(b_outer: list[int], b_inner: list[int]) -> list[int]:
    out = []
    for mask in b_inner:
        v = 0
        for bit, vec in enumerate(b_outer):
            if (mask >> bit) & 1:
                v ^= vec
        out.append(v)
    return out


def restrict_cubic_to_hyperplane(form: Alt3Form, normal_mask: int) -> Alt3Form:
    n = form.n
    require(normal_mask != 0, "Zero normal")
    piv = (normal_mask & -normal_mask).bit_length() - 1
    h_basis = []
    for c in range(n):
        if c == piv:
            continue
        if (normal_mask >> c) & 1:
            h_basis.append((1 << c) | (1 << piv))
        else:
            h_basis.append(1 << c)
    m = n - 1
    edges = []
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                if form.eval3(h_basis[i], h_basis[j], h_basis[k]):
                    edges.append((i, j, k))
    return Alt3Form(m, edges)


def extract_parity_set_from_code_subspace(
    target_form: Alt3Form,
    code_len: int,
    code_basis: list[int],
    subspace_basis_in_C0: list[int] | None = None,
) -> list[int]:
    n = target_form.n
    has_0 = [b for b in code_basis if b & 1]
    no_0 = [b for b in code_basis if not (b & 1)]
    piv = has_0[0]
    c0_basis = no_0 + [b ^ piv for b in has_0[1:]]

    if subspace_basis_in_C0 is None:
        h_codewords = c0_basis
    else:
        require(len(subspace_basis_in_C0) == n, "Subspace dim mismatch")
        h_codewords = []
        for mask in subspace_basis_in_C0:
            cw = 0
            for bit, bvec in enumerate(c0_basis):
                if (mask >> bit) & 1:
                    cw ^= bvec
            h_codewords.append(cw)

    edges_h = []
    for i in range(n):
        for j in range(i + 1, n):
            uij = h_codewords[i] & h_codewords[j]
            for k in range(j + 1, n):
                if (uij & h_codewords[k]).bit_count() & 1:
                    edges_h.append((i, j, k))
    f_h = Alt3Form(n, edges_h)

    require(target_form.radical_dim == 0, "Pass reduced non-degenerate form")
    ctx = prepare_iso_context(target_form, f_h)
    require(ctx is not None, "Target form not isomorphic to code subspace")
    ext = find_extension(ctx, [])
    require(ext is not None, "No isomorphism extension found")
    lin_map = build_linear_map(ctx[2], ext, n)

    cols = []
    for i in range(n):
        v = lin_map[1 << i]
        cw = 0
        for b in range(n):
            if (v >> b) & 1:
                cw ^= h_codewords[b]
        cols.append(cw)

    parities = []
    for r in range(code_len):
        rv = 0
        for i in range(n):
            if (cols[i] >> r) & 1:
                rv |= 1 << i
        if rv != 0:
            parities.append(rv)
    cnt = Counter(parities)
    parities_clean = sorted(y for y, c in cnt.items() if (c & 1))
    verify_parity_set(n, target_form.edges, parities_clean)
    return parities_clean


def lift_parity_set_from_quotient(form: Alt3Form, red_parities: list[int]) -> list[int]:
    d = form.radical_dim
    if d == 0:
        return red_parities
    n = form.n
    rad_basis = rref_basis(form.radical_vecs[1:], n)
    piv_cols = [(r & -r).bit_length() - 1 for r in rad_basis]
    piv_set = set(piv_cols)
    comp_cols = [c for c in range(n) if c not in piv_set]
    m = len(comp_cols)
    require(m == n - d, "Complement dim mismatch")

    phi = []
    for c in comp_cols:
        fv = 1 << c
        for t, rvec in enumerate(rad_basis):
            if (rvec >> c) & 1:
                fv |= 1 << piv_cols[t]
        for rvec in rad_basis:
            require(((fv & rvec).bit_count() & 1) == 0, "Pullback not vanishing on radical")
        phi.append(fv)

    lifted = []
    for y_red in red_parities:
        y_full = 0
        for j in range(m):
            if (y_red >> j) & 1:
                y_full ^= phi[j]
        lifted.append(y_full)
    lifted.sort()
    verify_parity_set(n, form.edges, lifted)
    return lifted


def main() -> None:
    print("=== [1] UNIVERSAL ODDNESS REDUCTION CHECK ===")
    odd_checked = verify_universal_oddness_reduction()
    print(f"  Verified XOR-translation oddness shrink on {odd_checked} shifted even CCZ parity sets [PASS].")

    print("\n=== [2] PLESS MASS CERTIFICATION OF ALL [2m, m] SELF-DUAL CODES (2m = 8..20) ===")
    catalog = build_complete_catalog_2m_8_to_20()
    pless_summary: dict[str, dict[str, int]] = {}
    d4_bases: dict[str, tuple[int, list[int]]] = {}
    d4_by_len: dict[int, list[tuple[str, int, list[int], list[list[int]]]]] = {}

    for length in (8, 10, 12, 14, 16, 18, 20):
        target = mass_self_dual(length)
        fact = math.factorial(length)
        mass_sum = 0
        entries = catalog[length]
        verified_bases: list[tuple[str, list[int], int]] = []
        d4_cnt = 0
        indecomp_d4_cnt = 0
        d4_by_len[length] = []

        for name, L, gens in entries:
            require(L == length, f"Length mismatch for {name}")
            basis, dmin = verify_self_dual(length, gens)
            # Pairwise inequivalence check among all codes of this length
            for prev_name, prev_b, prev_d in verified_bases:
                if prev_d == dmin:
                    require(
                        not codes_are_equivalent(length, basis, prev_b),
                        f"Duplicate self-dual code at len {length}: {name} == {prev_name}",
                    )
            verified_bases.append((name, basis, dmin))
            aut_ord, corbs = code_automorphism_order_and_coord_orbits(length, basis)
            require(fact % aut_ord == 0, f"|Aut|={aut_ord} does not divide {length}!")
            cnt = fact // aut_ord
            mass_sum += cnt
            if dmin >= 4:
                d4_cnt += 1
                d4_bases[name] = (length, basis)
                d4_by_len[length].append((name, length, basis, corbs))
                # Canonical quotient check: puncture independence + indecomposability <-> rad == 0
                f0 = cubic_from_self_dual_puncture(length, basis, 0)
                if f0.radical_dim == 0:
                    indecomp_d4_cnt += 1
                # Verify canonical puncture independence across distinct coordinate orbits!
                for orb in corbs[1:]:
                    fp = cubic_from_self_dual_puncture(length, basis, orb[0])
                    require(
                        are_isomorphic(f0, fp),
                        f"Puncture dependence detected for {name} at p={orb[0]}!",
                    )

        require(mass_sum == target, f"Pless mass mismatch at 2m={length}: {mass_sum} != {target}")
        pless_summary[str(length)] = {
            "target": target,
            "total_codes": len(entries),
            "d4_codes": d4_cnt,
            "indecomp_d4_codes": indecomp_d4_cnt,
        }
        print(
            f"  2m={length:2d} (n={length // 2 - 1}): mass={mass_sum} == {target} "
            f"[total={len(entries):2d}, d>=4: {d4_cnt}, indecomp d>=4: {indecomp_d4_cnt}] [EXACT]"
        )

    print("\n=== [3] COMPLETE GL_n(F_2) ORBIT ATLAS & MINIMAL PARITY SETS (n = 3..7, 20 ORBITS) ===")
    # Non-degenerate witness registry keyed by (nu, rank_histogram)
    h18_f6_codim2 = compose_subspace_bases(hyperplane_basis(8, 74), hyperplane_basis(7, 82))
    nondeg_witnesses: dict[tuple[int, tuple], tuple[int, str, int, list[int], list[int] | None]] = {
        (3, ((2, 7),)): (7, "e8 [8,4,4]", 8, d4_bases["e8"][1], None),
        (5, ((2, 15), (4, 16))): (11, "d12 [12,6,4]", 12, d4_bases["d12"][1], None),
        (6, ((2, 14), (4, 49))): (13, "e7^2+ [14,7,4]", 14, d4_bases["e7^2+"][1], None),
        (6, ((2, 7), (4, 56))): (15, "f16 [16,8,4] codim-1", 16, d4_bases["f16"][1], hyperplane_basis(7, 0b0110010)),
        (6, ((4, 63),)): (17, "h18 [18,9,4] codim-2", 18, d4_bases["h18"][1], h18_f6_codim2),
        (7, ((2, 63), (6, 64))): (15, "d16+ [16,8,4]", 16, d4_bases["d16+"][1], None),
        (7, ((2, 13), (4, 82), (6, 32))): (15, "f16 [16,8,4]", 16, d4_bases["f16"][1], None),
        (7, ((2, 3), (4, 76), (6, 48))): (17, "h18 [18,9,4] codim-1", 18, d4_bases["h18"][1], hyperplane_basis(8, 0b01001010)),
        (7, ((2, 7), (4, 56), (6, 64))): (19, "c20_3 [20,10,4] codim-2", 20, d4_bases["c20_3"][1], [7, 8, 17, 34, 65, 130, 256]),
        (7, ((4, 63), (6, 64))): (19, "c20_5 [20,10,4] codim-2", 20, d4_bases["c20_5"][1], [5, 9, 16, 34, 64, 130, 256]),
        (7, ((2, 1), (4, 30), (6, 96))): (19, "c20_6 [20,10,4] codim-2", 20, d4_bases["c20_6"][1], [7, 11, 18, 34, 66, 130, 256]),
    }

    orbit_counts_by_n: dict[str, int] = {}
    tight_nondeg_by_n: dict[str, int] = {}
    tight_total_by_n: dict[str, int] = {}
    orbits_json: dict[str, list[dict]] = {}
    ref_forms_by_n: dict[int, list[tuple[str, Alt3Form]]] = {}
    n7_orbit_sum = 0

    for n in (3, 4, 5, 6, 7):
        gl_n = gl_order(n)
        if n <= 6:
            raw_orbs = bfs_all_orbits_small(n)
            entries_n = []
            for idx, (mask, osz) in enumerate(raw_orbs, 1):
                f = Alt3Form(n, int_to_edges(n, mask))
                stab = stabilizer_order(f)
                require(gl_n % stab == 0 and gl_n // stab == osz, "Orbit-stabilizer mismatch")
                entries_n.append((f"O_{n}.{idx}", f, osz, stab))
        else:
            raw7 = certify_all_n7_orbits()
            entries_n = [(f"O_7.{idx}", f, osz, stab) for idx, (f, osz, stab, _) in enumerate(raw7, 1)]
            n7_orbit_sum = sum(osz for _, _, osz, _ in entries_n)
            require(n7_orbit_sum == (1 << 35) - 1, "n=7 orbit sum != 2^35 - 1")

        ref_forms_by_n[n] = [(oid, f) for oid, f, _, _ in entries_n]
        orbit_counts_by_n[str(n)] = len(entries_n)
        t_nondeg = 0
        t_tot = 0
        n_recs = []
        print(f"\n  --- n = {n} ({len(entries_n)} nonzero orbits, sum = {sum(x[2] for x in entries_n)}) ---")
        for oid, form, osz, stab in entries_n:
            d, red = quotient_by_radical(form)
            nu = n - d
            fl = 2 * nu + 1
            rhist = dict(form.rank_histogram())
            low_f = rhist.get(0, 0) + rhist.get(2, 0)
            key = (nu, red.rank_histogram())
            require(key in nondeg_witnesses, f"Missing witness for {oid} key={key}")
            delta_exact, w_desc, clen, cbasis, sub_b = nondeg_witnesses[key]
            red_parities = extract_parity_set_from_code_subspace(red, clen, cbasis, sub_b)
            require(len(red_parities) == delta_exact, f"Parity count mismatch for {oid}")
            full_parities = lift_parity_set_from_quotient(form, red_parities)
            require(len(full_parities) == delta_exact, f"Lifted parity count mismatch for {oid}")
            require((delta_exact & 1) == 1 and delta_exact >= fl, f"Oddness/floor violation for {oid}")
            delta_exc = delta_exact - fl
            if delta_exc == 0:
                t_tot += 1
                if d == 0:
                    t_nondeg += 1
            rec = {
                "id": oid,
                "n": n,
                "edges": [list(e) for e in form.edges],
                "orbit_size": osz,
                "stab_order": stab,
                "radical_dim": d,
                "nu": nu,
                "floor": fl,
                "delta_exact": delta_exact,
                "Delta_OP5": delta_exc,
                "low_f": low_f,
                "rank_histogram": {str(k): v for k, v in rhist.items()},
                "witness_code": w_desc,
                "verified_parity_set": full_parities,
            }
            n_recs.append(rec)
            print(
                f"    {oid:6s}: |O|={osz:11d}, |Stab|={stab:11d}, d={d}, nu={nu}, "
                f"fl={fl:2d}, delta={delta_exact:2d} (Delta={delta_exc:+d}), low={low_f:3d} | {w_desc}"
            )
        tight_nondeg_by_n[str(n)] = t_nondeg
        tight_total_by_n[str(n)] = t_tot
        orbits_json[str(n)] = n_recs

    print("\n=== [4] EXHAUSTIVE LOWER-BOUND HYPERPLANE SCANS (CERTIFYING EXACT delta AT n=6, 7) ===")
    # 1) Exhaustive scan of all hyperplanes of ALL [16, 8, 4] codes -> certifies exact delta <= 15 at n=6
    by_hist6: dict[tuple, list[tuple[str, Alt3Form]]] = {}
    for oid, oform in ref_forms_by_n[6]:
        if oform.radical_dim == 0:
            by_hist6.setdefault(oform.rank_histogram(), []).append((oid, oform))
    matched_n6_le15: set[str] = set()
    for cname, L, basis, _ in d4_by_len[16]:
        f_full = cubic_from_self_dual_puncture(L, basis, 0)
        for normal in range(1, 1 << 7):
            sub_f = restrict_cubic_to_hyperplane(f_full, normal)
            if sub_f.radical_dim != 0:
                continue
            for oid, oform in by_hist6.get(sub_f.rank_histogram(), []):
                if oid not in matched_n6_le15 and are_isomorphic(sub_f, oform):
                    matched_n6_le15.add(oid)
    require(matched_n6_le15 == {"O_6.4", "O_6.5"}, f"n=6 delta<=15 mismatch: {matched_n6_le15}")
    print(f"  [n=6] Exhaustive [16,8,4] hyperplane scan: delta <= 15 iff {sorted(matched_n6_le15)}; O_6.3 proved delta >= 17 [EXACT].")

    # 2) Exhaustive scan of all hyperplanes of ALL [18, 9, 4] codes -> certifies exact delta <= 17 at n=7
    by_hist7: dict[tuple, list[tuple[str, Alt3Form]]] = {}
    for oid, oform in ref_forms_by_n[7]:
        if oform.radical_dim == 0:
            by_hist7.setdefault(oform.rank_histogram(), []).append((oid, oform))
    matched_n7_le17: set[str] = set()
    for cname, L, basis, _ in d4_by_len[18]:
        f_full = cubic_from_self_dual_puncture(L, basis, 0)
        for normal in range(1, 1 << 8):
            sub_f = restrict_cubic_to_hyperplane(f_full, normal)
            if sub_f.radical_dim != 0:
                continue
            for oid, oform in by_hist7.get(sub_f.rank_histogram(), []):
                if oid not in matched_n7_le17 and are_isomorphic(sub_f, oform):
                    matched_n7_le17.add(oid)
    require(matched_n7_le17 == {"O_7.2", "O_7.9", "O_7.11"}, f"n=7 delta<=17 mismatch: {matched_n7_le17}")
    proved_ge19 = sorted(oid for oid, oform in ref_forms_by_n[7] if oform.radical_dim == 0 and oid not in matched_n7_le17)
    require(proved_ge19 == ["O_7.10", "O_7.7", "O_7.8"], f"n=7 delta>=19 mismatch: {proved_ge19}")
    print(f"  [n=7] Exhaustive [18,9,4] hyperplane scan: delta <= 17 iff {sorted(matched_n7_le17)}; proved delta >= 19 on {proved_ge19} [EXACT].")

    fact1 = {
        "n7_orbit_sum": n7_orbit_sum,
        "orbit_counts_by_n": orbit_counts_by_n,
        "orbits_n3_to_n7": orbits_json,
        "pless_masses": pless_summary,
        "proved_n6_le15": sorted(matched_n6_le15),
        "proved_n7_ge19": proved_ge19,
        "proved_n7_le17": sorted(matched_n7_le17),
        "tight_nondeg_counts_by_n": tight_nondeg_by_n,
        "tight_total_counts_by_n": tight_total_by_n,
        "total_nonzero_orbits_n3_to_n7": sum(orbit_counts_by_n.values()),
        "universal_oddness_checked": odd_checked,
    }
    print("FACT1_JSON: " + json.dumps(fact1, sort_keys=True))
    print("verify_self_dual_op5 PASSED.")


if __name__ == "__main__":
    main()
