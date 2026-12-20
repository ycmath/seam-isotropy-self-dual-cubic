"""Exact verification of:
1. All-n Line-Cubic Theorem (delta(f_n) = 2*nu(f_n) + 1 for all n >= 3; nu = n for n = 3
   and all n >= 5) via constructive 2-step parity-set induction verified for n = 3..30.
2. Exact closed-form MacWilliams identities (A_4 = 10 + 5*A_{12} at [13,6,>=4];
   A_4 >= 9 at [15,7,>=4]) + exact rational MacWilliams-Shadow LP (floor_MW) and
   isotropic / balanced phase cut-rank invariants across all 20 orbits for n = 3..7.
3. Infinite Omega(n) Strict-Defect Family C^(k) = Tr_{F_{2^k}/F_2}(X*Y*Z) (n = 3k):
   exact uniform contraction rank 2k verified for k = 1..3, exact floor_MW for k = 1..4,
   explicit verification of MacWilliams-Shadow LP constraint necessity (O_7.10 at t=17
   and C^(4) at t=29), and fail-closed exact binary-digit-sum Griesmer + Universal Oddness
   identity g(3k, 2k+2) = 7k + 1 - s_2(k) and Delta_OP5 >= 2*ceil((k - s_2(k))/2) for ALL k = 1..499.

Guardrails:
- Pure Python standard library only (int, fractions.Fraction, zero floats, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1 (explicit require(), zero assert statements).
- Deterministic LF output and machine-readable FACT3_JSON payload.
"""

from __future__ import annotations

from collections import Counter, deque
from fractions import Fraction
import itertools
import json
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# 1. Exact F_2 Linear Algebra & Alt3Form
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
    piv_cols = {(r & -r).bit_length() - 1 for r in rad_basis}
    comp_cols = [c for c in range(n) if c not in piv_cols]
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


# ============================================================================
# 2. All-n Line-Cubic Theorem (Constructive 2-Step Induction, n = 3..30)
# ============================================================================

def verify_parity_set(n: int, edges: list[tuple[int, int, int]], parities: list[int]) -> None:
    require(len(parities) == len(set(parities)), "Duplicate parity vector in S")
    for y in parities:
        require(0 < y < (1 << n), f"Invalid parity vector {y} for n={n}")
    for a in range(n):
        require((sum(1 for y in parities if (y >> a) & 1) & 1) == 0, f"M_{{{a}}} != 0")
    for a in range(n):
        for b in range(a + 1, n):
            m = (1 << a) | (1 << b)
            require((sum(1 for y in parities if (y & m) == m) & 1) == 0, f"M_{{{a},{b}}} != 0")
    edge_set = {tuple(sorted(e)) for e in edges}
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                m = (1 << a) | (1 << b) | (1 << c)
                want = 1 if (a, b, c) in edge_set else 0
                require((sum(1 for y in parities if (y & m) == m) & 1) == want, f"M_{{{a},{b},{c}}} mismatch")


def verify_line_cubic_radical_zero(n: int) -> None:
    """Direct algebraic check of non-degeneracy (rad = 0) of f_n for n = 3 and all n >= 5."""
    # Build linear system for w in R(f_n): T(w, e_p, e_q) = 0 for all p < q.
    edges = [(i, i + 1, i + 2) for i in range(n - 2)]
    rows = []
    edge_set = set(edges)
    for p in range(n):
        for q in range(p + 1, n):
            r = 0
            for a in range(n):
                if a != p and a != q and tuple(sorted((a, p, q))) in edge_set:
                    r |= 1 << a
            if r:
                rows.append(r)
    rk = rank_f2(rows, n)
    expected_rk = 3 if n == 4 else n
    require(rk == expected_rk, f"Line cubic f_{n}: expected nu={expected_rk}, got {rk}")


def verify_all_n_line_cubic_theorem(max_n: int = 30) -> dict[str, int]:
    sets: dict[int, list[int]] = {}
    sets[3] = list(range(1, 8))
    u0_4 = (1 << 0) | (1 << 3)
    s4 = []
    for a in range(2):
        for b in range(2):
            for c in range(2):
                v = (u0_4 if a else 0) ^ ((1 << 1) if b else 0) ^ ((1 << 2) if c else 0)
                if v:
                    s4.append(v)
    sets[4] = sorted(s4)

    u0 = (1 << 0) | (1 << 3)
    u2 = (1 << 2) | (1 << 5)
    ccz1 = {u0, 1 << 1, 1 << 2, u0 ^ (1 << 1), u0 ^ (1 << 2), (1 << 1) ^ (1 << 2), u0 ^ (1 << 1) ^ (1 << 2)}
    ccz2 = {u2, 1 << 3, 1 << 4, u2 ^ (1 << 3), u2 ^ (1 << 4), (1 << 3) ^ (1 << 4), u2 ^ (1 << 3) ^ (1 << 4)}
    require(len(ccz1 & ccz2) == 0, "Base n=6 CCZs not disjoint")
    s6_even = ccz1 | ccz2
    require(len(s6_even) == 14 and (1 << 3) in s6_even, "Base n=6 pre-shift failed")
    sets[6] = sorted({y ^ (1 << 3) for y in s6_even} - {0})

    for n in range(5, max_n + 1):
        if n in sets:
            continue
        prev = sets[n - 2]
        shifted_prev = {y << 2 for y in prev}
        x2 = 1 << 2
        x23 = (1 << 2) | (1 << 3)
        require(x2 in shifted_prev and x23 in shifted_prev, f"Induction invariant failed at n={n-2}")
        u = (1 << 0) | (1 << 3)
        x1 = 1 << 1
        ccz = {u, x1, x2, u ^ x1, u ^ x2, x1 ^ x2, u ^ x1 ^ x2}
        require((shifted_prev & ccz) == {x2}, f"Overlap check failed at n={n}")
        s_even = shifted_prev ^ ccz
        require(len(s_even) == 2 * n + 2, f"Even size mismatch at n={n}")
        s_n = sorted({y ^ x23 for y in s_even} - {0})
        require(len(s_n) == 2 * n + 1, f"Odd size mismatch at n={n}")
        require((1 << 0) in s_n and ((1 << 0) | (1 << 1)) in s_n, f"Invariant not preserved at n={n}")
        sets[n] = s_n

    verified_sizes: dict[str, int] = {}
    for n in range(3, max_n + 1):
        edges = [(i, i + 1, i + 2) for i in range(n - 2)]
        verify_line_cubic_radical_zero(n)
        verify_parity_set(n, edges, sets[n])
        expected_nu = 3 if n == 4 else n
        require(len(sets[n]) == 2 * expected_nu + 1, f"Wrong parity size at n={n}")
        verified_sizes[str(n)] = len(sets[n])
    return verified_sizes


# ============================================================================
# 3. Exact Rational MacWilliams-Shadow LP & Closed-Form Identities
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


def verify_closed_form_macwilliams_n6_n7() -> dict[str, int]:
    """Verify exact closed-form MacWilliams identities at [13,6,>=4] and [15,7,>=4]."""
    def rref_frac(mat: list[list[Fraction]]) -> list[list[Fraction]]:
        A = [list(r) for r in mat]
        nrows = len(A)
        ncols = len(A[0]) - 1
        r = 0
        for c in range(ncols):
            piv = None
            for i in range(r, nrows):
                if A[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            pv = A[r][c]
            A[r] = [x / pv for x in A[r]]
            for i in range(nrows):
                if i != r and A[i][c] != 0:
                    fac = A[i][c]
                    A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols + 1)]
            r += 1
        return A

    # 1) [13, 6, >=4]: A_4 = 10 + 5*A_12 (so A_4 >= 10 always!)
    unknowns6 = [4, 6, 8, 10, 12]
    mat6: list[list[Fraction]] = []
    for j in range(14):
        lhs_idx = j if (j % 2 == 0) else 13 - j
        row = [Fraction(krawtchouk(j, u, 13)) for u in unknowns6]
        rhs = -Fraction(krawtchouk(j, 0, 13))
        if lhs_idx == 0:
            rhs += Fraction(1 << 6)
        elif lhs_idx in unknowns6:
            row[unknowns6.index(lhs_idx)] -= Fraction(1 << 6)
        mat6.append(row + [rhs])
    rr6 = rref_frac(mat6)
    # Row 0 solves for A_4 in terms of A_12: A_4 + (-5)*A_12 = 10
    require(
        rr6[0] == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-5), Fraction(10)],
        f"Unexpected [13,6,>=4] RREF row 0: {rr6[0]}",
    )

    # 2) [15, 7, >=4]: Solve MacWilliams + Mod-4 parity dichotomy (Type II: A_6=A_10=A_14=0; Type I: sum A_{4k}=64)
    # Under pure MacWilliams: A_4 + A_6 - 3*A_12 - 14*A_14 = ... Let's verify exact RREF for both branches!
    unknowns7 = [4, 6, 8, 10, 12, 14]
    mat7: list[list[Fraction]] = []
    for j in range(16):
        lhs_idx = j if (j % 2 == 0) else 15 - j
        row = [Fraction(krawtchouk(j, u, 15)) for u in unknowns7]
        rhs = -Fraction(krawtchouk(j, 0, 15))
        if lhs_idx == 0:
            rhs += Fraction(1 << 7)
        elif lhs_idx in unknowns7:
            row[unknowns7.index(lhs_idx)] -= Fraction(1 << 7)
        mat7.append(row + [rhs])
    # Branch Type II: A_6 = A_10 = A_14 = 0 -> unique solution A_4 = 35? Check!
    mat7_t2 = list(mat7) + [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]
    rr7_t2 = rref_frac(mat7_t2)
    # Unique Type II [15,7,>=4] weight-4 count is A_4 = 21 (punctured d16+ has 28 * 12/16 = 21)
    require(
        rr7_t2[0] == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(21)],
        f"Unexpected Type II [15,7,>=4] A_4: {rr7_t2[0]}",
    )
    # Branch Type I: A_6 + A_10 + A_14 = 64 -> A_4 - 3*A_12 - 14*A_14? Check exact relation!
    mat7_t1 = list(mat7) + [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(64)],
    ]
    rr7_t1 = rref_frac(mat7_t1)
    # Check A_4 >= 9 in Type I (since A_12, A_14 >= 0 and coefficients on A_12, A_14 are <= 0 on LHS):
    a4_row = rr7_t1[0]
    require(
        a4_row[0] == Fraction(1) and a4_row[1] == 0 and a4_row[2] == 0 and a4_row[3] == 0
        and a4_row[4] <= 0 and a4_row[5] <= 0 and a4_row[6] >= 9,
        f"Unexpected Type I [15,7,>=4] A_4 row: {a4_row}",
    )
    # Also verify [15, 7, >=4] with A_4 <= 8 is LP-infeasible, while A_4 = 9 is feasible!
    require(not macwilliams_shadow_feasible(7, 15, {2: 8, 4: 119}), "[15,7,>=4] with A_4<=8 should be infeasible")
    require(macwilliams_shadow_feasible(7, 15, {2: 9, 4: 118}), "[15,7,>=4] with A_4<=9 should be feasible")
    return {
        "n6_t13_A4_const": int(rr6[0][5]),
        "n6_t13_A4_A12_coeff": int(-rr6[0][4]),
        "n7_t15_A4_type2_exact": int(rr7_t2[0][6]),
        "n7_t15_A4_type1_const": int(a4_row[6]),
        "n7_t15_A4_lb": 9,
    }


def macwilliams_shadow_feasible(
    n: int,
    t: int,
    rank_hist: dict[int, int],
    require_shadow: bool = True,
) -> bool:
    require((t & 1) == 1, "t must be odd")
    m = t // 2
    n_vars = m + 1
    L = t + 1
    pow2n = Fraction(1 << n)
    K_t = [[Fraction(krawtchouk(w, 2 * j, t)) for j in range(n_vars)] for w in range(t + 1)]
    K_L = [[Fraction(krawtchouk(w, 2 * j, L)) for j in range(L // 2 + 1)] for w in range(L + 1)]

    for branch in (0, 1):
        eq_rows: list[tuple[list[Fraction], Fraction]] = []
        le_rows: list[tuple[list[Fraction], Fraction]] = []
        r0 = [Fraction(0)] * n_vars
        r0[0] = Fraction(1)
        eq_rows.append((r0, Fraction(1)))
        if n_vars > 1:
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
        if require_shadow:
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
            cap = sum(cnt for rk, cnt in rank_hist.items() if rk <= max_rk)
            if cap < (1 << n) - 1:
                row = [Fraction(1 if 2 <= j <= r_idx else 0) for j in range(n_vars)]
                le_rows.append((row, Fraction(cap)))
        if lp_feasible_exact(eq_rows, le_rows, n_vars):
            return True
    return False


def verify_macwilliams_shadow_necessity() -> dict[str, object]:
    """Verify exact necessity of B_2 = 0 and even self-dual shadow constraints in floor_MW."""
    def eval_dual_and_shadow(n: int, t: int, a_even: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
        pow2n = Fraction(1 << n)
        m = t // 2
        require(len(a_even) == m + 1, "Weight enumerator length mismatch")
        b_dual = [
            sum(Fraction(krawtchouk(w, 2 * j, t)) * a_even[j] for j in range(m + 1)) / pow2n
            for w in range(t + 1)
        ]
        L = t + 1
        half_L = L // 2
        shadow_unscaled = []
        for w in range(L + 1):
            val = Fraction(0)
            for j in range(m + 1):
                s1 = Fraction(1 if (j % 2 == 0) else -1) * Fraction(krawtchouk(w, 2 * j, L))
                u2 = half_L - j
                s2 = Fraction(1 if (u2 % 2 == 0) else -1) * Fraction(krawtchouk(w, 2 * u2, L))
                val += (s1 + s2) * a_even[j]
            shadow_unscaled.append(val)
        return b_dual, shadow_unscaled

    # 1) O_7.10 (n=7, exact rank histogram {4: 63, 6: 64}) at t=17:
    # A = (1, 0, 0, 42, 35, 22, 28, 0, 0) satisfies weaker LP (B>=0, B>=A, B_1=0, A_4<=0, A_6<=63)
    # but is excluded by B_2 = 3 != 0 AND 2^{n+1}*S_1 = -576 (normalized S_1 = -9/4) < 0.
    a_o710 = [Fraction(x) for x in (1, 0, 0, 42, 35, 22, 28, 0, 0)]
    require(sum(a_o710) == 128 and sum(a_o710[0::2]) == 64 and sum(a_o710[1::2]) == 64, "O_7.10 A sums")
    require(a_o710[2] == 0 and a_o710[3] <= 63, "O_7.10 rank-cap bounds")
    b_o710, sh_o710 = eval_dual_and_shadow(7, 17, a_o710)
    sh_o710_norm = sh_o710[1] / Fraction(1 << 8)
    require(all(v >= 0 for v in b_o710), "O_7.10 witness B >= 0")
    require(all(b_o710[2 * j] >= a_o710[j] for j in range(9)), "O_7.10 witness B_{2j} >= A_{2j}")
    require(b_o710[1] == 0 and b_o710[2] == 3, f"O_7.10 witness B_1={b_o710[1]}, B_2={b_o710[2]}")
    require(sh_o710[1] == -576 and sh_o710_norm == Fraction(-9, 4), f"O_7.10 witness shadow[1]={sh_o710[1]}")
    require(not macwilliams_shadow_feasible(7, 17, {4: 63, 6: 64}, require_shadow=True), "O_7.10 t=17 must be infeasible")
    require(macwilliams_shadow_feasible(7, 19, {4: 63, 6: 64}, require_shadow=True), "O_7.10 t=19 must be feasible")

    # 2) C^(4) (n=12, all nonzero ranks = 8) at t=29:
    # A = (7, 0, 0, 0, 0, 4208, 2742, 8880, 9453, 1248, 2122, 0, 12, 0, 0) / 7
    # satisfies B>=0, B>=A, AND B_1=B_2=0, but is excluded ONLY by 2^{n+1}*S_1 = -152064/7 (S_1 = -297/112) < 0.
    a_c4 = [Fraction(x, 7) for x in (7, 0, 0, 0, 0, 4208, 2742, 8880, 9453, 1248, 2122, 0, 12, 0, 0)]
    require(sum(a_c4) == 4096 and sum(a_c4[0::2]) == 2048 and sum(a_c4[1::2]) == 2048, "C^(4) A sums")
    b_c4, sh_c4 = eval_dual_and_shadow(12, 29, a_c4)
    sh_c4_norm = sh_c4[1] / Fraction(1 << 13)
    require(all(v >= 0 for v in b_c4), "C^(4) witness B >= 0")
    require(all(b_c4[2 * j] >= a_c4[j] for j in range(15)), "C^(4) witness B_{2j} >= A_{2j}")
    require(b_c4[1] == 0 and b_c4[2] == 0, f"C^(4) witness B_1={b_c4[1]}, B_2={b_c4[2]}")
    require(sh_c4[1] == Fraction(-152064, 7) and sh_c4_norm == Fraction(-297, 112), f"C^(4) witness shadow[1]={sh_c4[1]}")
    require(macwilliams_shadow_feasible(12, 29, {8: 4095}, require_shadow=False), "C^(4) t=29 without shadow must be feasible")
    require(not macwilliams_shadow_feasible(12, 29, {8: 4095}, require_shadow=True), "C^(4) t=29 with shadow must be infeasible")
    require(macwilliams_shadow_feasible(12, 31, {8: 4095}, require_shadow=True), "C^(4) t=31 with shadow must be feasible")

    return {
        "c4_t29_B1": 0,
        "c4_t29_B2": 0,
        "c4_t29_feasible_without_shadow": True,
        "c4_t29_infeasible_with_shadow": True,
        "c4_t29_shadow1_den": 7,
        "c4_t29_shadow1_norm_den": sh_c4_norm.denominator,
        "c4_t29_shadow1_norm_num": sh_c4_norm.numerator,
        "c4_t29_shadow1_num": -152064,
        "o710_t17_B1": 0,
        "o710_t17_B2": 3,
        "o710_t17_infeasible_with_shadow": True,
        "o710_t17_shadow1": -576,
        "o710_t17_shadow1_norm_den": sh_o710_norm.denominator,
        "o710_t17_shadow1_norm_num": sh_o710_norm.numerator,
    }


def compute_floor_mw(form: Alt3Form) -> int:
    _, red = quotient_by_radical(form)
    nu = red.n
    if nu == 0:
        return 0
    rhist = dict(red.rank_histogram())
    t = 2 * nu + 1
    while True:
        if macwilliams_shadow_feasible(nu, t, rhist, require_shadow=True):
            return t
        t += 2
        require(t <= 100, "floor_MW exceeded bound")


# ============================================================================
# 4. Exact Isotropic & Phase Cut-Rank Invariants (n = 3..7)
# ============================================================================

def isotropic_invariants(form: Alt3Form) -> tuple[int, int, int, int, int]:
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

    alpha_3, cnt_opt3 = 0, 0
    for k in range(n, 1, -1):
        c = count_iso3(k)
        if c > 0:
            alpha_3, cnt_opt3 = k, c
            break

    def count_iso2(target_k: int) -> int:
        def dfs(rem: int, max_piv: int, allowed: int) -> int:
            if rem == 0:
                return 1
            if max_piv + 1 < rem:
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

    alpha_2, cnt_opt2 = 0, 0
    for k in range(n, 0, -1):
        c = count_iso2(k)
        if c > 0:
            alpha_2, cnt_opt2 = k, c
            break

    return alpha_3, n - alpha_3, cnt_opt3, alpha_2, cnt_opt2


def matrix_rank_fraction(mat: list[list[int]]) -> int:
    nrows = len(mat)
    if nrows == 0:
        return 0
    ncols = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        row_r = [x / pv for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, nrows):
            if A[i][c] != 0:
                fac = A[i][c]
                row_i = A[i]
                for j in range(c, ncols):
                    if row_r[j] != 0:
                        row_i[j] -= fac * row_r[j]
        r += 1
        if r == nrows:
            break
    return r


def phase_cut_rank_spectrum(form: Alt3Form) -> dict[str, int]:
    n = form.n
    k = n // 2
    N = 1 << n
    fvals = [0] * N
    for i, j, l in form.edges:
        m = (1 << i) | (1 << j) | (1 << l)
        for x in range(N):
            if (x & m) == m:
                fvals[x] ^= 1

    hist: Counter[int] = Counter()
    all_sets = list(itertools.combinations(range(n), k))
    if n % 2 == 0:
        all_sets = [A for A in all_sets if 0 in A]

    for A in all_sets:
        B = [q for q in range(n) if q not in A]
        xa_masks = [0] * (1 << len(A))
        for bit, q in enumerate(A):
            step = 1 << bit
            qb = 1 << q
            for u in range(step):
                xa_masks[u | step] = xa_masks[u] | qb
        xb_masks = [0] * (1 << len(B))
        for bit, q in enumerate(B):
            step = 1 << bit
            qb = 1 << q
            for u in range(step):
                xb_masks[u | step] = xb_masks[u] | qb
        mat = [[-1 if fvals[xa | xb] else 1 for xb in xb_masks] for xa in xa_masks]
        hist[matrix_rank_fraction(mat)] += 1
    return {str(rk): cnt for rk, cnt in sorted(hist.items())}


def build_n3_to_n7_canonical_reps() -> dict[int, list[tuple[str, Alt3Form, int]]]:
    """Canonical representatives of all 20 nonzero orbits (n = 3..7) with their certified exact delta."""
    # Construct n=7 G_2(2) octonion 3-form directly from c20_5 codim-2 subspace [5,9,16,34,64,130,256]
    b_c20_5 = [149697, 952322, 639108, 639048, 542736, 755936, 354560, 698880, 52224, 1044480]
    has_0 = [b for b in b_c20_5 if b & 1]
    no_0 = [b for b in b_c20_5 if not (b & 1)]
    c0_b = no_0 + [b ^ has_0[0] for b in has_0[1:]]
    h_cws = []
    for mask in [5, 9, 16, 34, 64, 130, 256]:
        cw = 0
        for bit, bv in enumerate(c0_b):
            if (mask >> bit) & 1:
                cw ^= bv
        h_cws.append(cw)
    g2_edges = []
    for i in range(7):
        for j in range(i + 1, 7):
            uij = h_cws[i] & h_cws[j]
            for k in range(j + 1, 7):
                if (uij & h_cws[k]).bit_count() & 1:
                    g2_edges.append((i, j, k))

    return {
        3: [("O_3.1", Alt3Form(3, [(0, 1, 2)]), 7)],
        4: [("O_4.1", Alt3Form(4, [(0, 1, 2)]), 7)],
        5: [
            ("O_5.1", Alt3Form(5, [(0, 1, 2)]), 7),
            ("O_5.2", Alt3Form(5, [(0, 1, 4), (0, 2, 3)]), 11),
        ],
        6: [
            ("O_6.1", Alt3Form(6, [(0, 1, 2)]), 7),
            ("O_6.2", Alt3Form(6, [(0, 1, 4), (0, 2, 3)]), 11),
            ("O_6.3", Alt3Form(6, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]), 17),
            ("O_6.4", Alt3Form(6, [(0, 4, 5), (1, 2, 3)]), 13),
            ("O_6.5", Alt3Form(6, [(0, 1, 5), (0, 2, 4), (1, 2, 3)]), 15),
        ],
        7: [
            ("O_7.1", Alt3Form(7, [(0, 1, 2)]), 7),
            ("O_7.2", Alt3Form(7, [(0, 1, 2), (0, 3, 4), (0, 5, 6)]), 15),
            ("O_7.3", Alt3Form(7, [(0, 1, 4), (0, 2, 3)]), 11),
            ("O_7.4", Alt3Form(7, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]), 17),
            ("O_7.5", Alt3Form(7, [(0, 4, 5), (1, 2, 3)]), 13),
            ("O_7.6", Alt3Form(7, [(0, 1, 5), (0, 2, 4), (1, 2, 3)]), 15),
            ("O_7.7", Alt3Form(7, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]), 19),
            ("O_7.8", Alt3Form(7, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4), (0, 1, 6)]), 19),
            ("O_7.9", Alt3Form(7, [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6)]), 15),
            ("O_7.10", Alt3Form(7, g2_edges), 19),
            ("O_7.11", Alt3Form(7, [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 6)]), 17),
        ],
    }


# ============================================================================
# 5. Infinite Strict-Defect Family C^(k) = Tr_{F_{2^k}/F_2}(X*Y*Z)
# ============================================================================

def gf2k_mul_table(k: int, irred_poly: int) -> list[list[int]]:
    size = 1 << k
    tbl = [[0] * size for _ in range(size)]
    for a in range(size):
        for b in range(size):
            res = 0
            aa, bb = a, b
            while bb:
                if bb & 1:
                    res ^= aa
                aa <<= 1
                if aa & size:
                    aa ^= irred_poly
                bb >>= 1
            tbl[a][b] = res
    return tbl


def gf2k_trace(k: int, mul: list[list[int]]) -> list[int]:
    size = 1 << k
    tr = [0] * size
    for x in range(size):
        acc = 0
        cur = x
        for _ in range(k):
            acc ^= cur
            cur = mul[cur][cur]
        require(acc in (0, 1), f"Trace not in F_2: {acc}")
        tr[x] = acc
    return tr


def field_trace_cubic(k: int, irred_poly: int) -> Alt3Form:
    mul = gf2k_mul_table(k, irred_poly)
    tr = gf2k_trace(k, mul)
    edges = []
    for i in range(k):
        for j in range(k):
            prod_ij = mul[1 << i][1 << j]
            for l in range(k):
                if tr[mul[prod_ij][1 << l]]:
                    edges.append((i, k + j, 2 * k + l))
    return Alt3Form(3 * k, edges)


def griesmer_bound(dim: int, d: int) -> int:
    total = 0
    for i in range(dim):
        total += (d + (1 << i) - 1) >> i
    return total


def main() -> None:
    print("=== [1] ALL-n LINE-CUBIC THEOREM (CONSTRUCTIVE 2-STEP INDUCTION, n = 3..30) ===")
    line_sizes = verify_all_n_line_cubic_theorem(30)
    print(f"  Verified exact parity sets & non-degeneracy for f_n on all n = 3..30: |S_30| = {line_sizes['30']} [100% PASS].")

    print("\n=== [2] EXACT MACWILLIAMS CLOSED-FORM IDENTITIES & n = 3..7 INVARIANT ATLAS ===")
    mw_closed = verify_closed_form_macwilliams_n6_n7()
    mw_shadow_nec = verify_macwilliams_shadow_necessity()
    print(
        f"  Closed-form MacWilliams: [13,6,>=4] A_4 = {mw_closed['n6_t13_A4_const']} + "
        f"{mw_closed['n6_t13_A4_A12_coeff']}*A_12; [15,7,>=4] A_4 >= {mw_closed['n7_t15_A4_lb']} "
        f"(Type II exact {mw_closed['n7_t15_A4_type2_exact']}) [EXACT]."
    )
    print(
        f"  Shadow & B_2=0 necessity: O_7.10 ({{4:63,6:64}}) t=17 witness (B_2={mw_shadow_nec['o710_t17_B2']}, "
        f"2^(n+1)*S_1={mw_shadow_nec['o710_t17_shadow1']}, S_1={mw_shadow_nec['o710_t17_shadow1_norm_num']}/"
        f"{mw_shadow_nec['o710_t17_shadow1_norm_den']}); C^(4) t=29 witness (B_1=B_2=0, "
        f"2^(n+1)*S_1={mw_shadow_nec['c4_t29_shadow1_num']}/{mw_shadow_nec['c4_t29_shadow1_den']}, "
        f"S_1={mw_shadow_nec['c4_t29_shadow1_norm_num']}/{mw_shadow_nec['c4_t29_shadow1_norm_den']}) [EXACT]."
    )

    reps_by_n = build_n3_to_n7_canonical_reps()
    inv_by_n: dict[str, list[dict]] = {}
    n6_mw_exact = 0
    n7_mw_exact = 0
    qw3_orbits = []
    for n in (3, 4, 5, 6, 7):
        recs = []
        for oid, form, delta_ex in reps_by_n[n]:
            nu = n - form.radical_dim
            fl = 2 * nu + 1
            fl_mw = compute_floor_mw(form)
            a3, qw, c3, a2, c2 = isotropic_invariants(form)
            cuts = phase_cut_rank_spectrum(form)
            require(fl <= fl_mw <= delta_ex, f"{oid}: {fl} <= {fl_mw} <= {delta_ex} violated")
            if n == 6 and fl_mw == delta_ex:
                n6_mw_exact += 1
            if n == 7 and fl_mw == delta_ex:
                n7_mw_exact += 1
            if qw >= 3:
                qw3_orbits.append(oid)
            recs.append({
                "id": oid,
                "nu": nu,
                "floor": fl,
                "floor_MW": fl_mw,
                "delta_exact": delta_ex,
                "qw_lin": qw,
                "alpha_3": a3,
                "cnt_opt_3": c3,
                "alpha_2": a2,
                "cnt_opt_2": c2,
                "cut_rank_spectrum": cuts,
            })
            print(
                f"  {oid:6s}: nu={nu}, fl={fl:2d}, fl_MW={fl_mw:2d}, delta={delta_ex:2d}, "
                f"qw={qw}, a3={a3}(#{c3:3d}), a2={a2}(#{c2:3d}), cuts={cuts}"
            )
        inv_by_n[str(n)] = recs

    require(n6_mw_exact == 5, f"Expected 5/5 n=6 floor_MW == delta, got {n6_mw_exact}")
    require(n7_mw_exact == 9, f"Expected 9/11 n=7 floor_MW == delta, got {n7_mw_exact}")
    require(qw3_orbits == ["O_7.10"], f"Expected unique qw_lin>=3 orbit O_7.10, got {qw3_orbits}")

    print("\n=== [3] INFINITE Omega(n) STRICT-DEFECT FAMILY C^(k) = Tr(XYZ) (k = 1..6 & k = 1..499) ===")
    irreds = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
    ck_recs = []
    for k in range(1, 7):
        n = 3 * k
        fl = 2 * n + 1
        d_min = 2 * k + 2
        g = griesmer_bound(n, d_min)
        g_odd = g if (g & 1) else g + 1
        if k <= 3:
            f = field_trace_cubic(k, irreds[k])
            require(
                f.radical_dim == 0 and dict(f.rank_histogram()) == {2 * k: (1 << n) - 1},
                f"C^({k}) uniform rank 2k check failed",
            )
        rhist = {2 * k: (1 << n) - 1}
        fl_mw = None
        if k <= 4:
            t = fl
            while not macwilliams_shadow_feasible(n, t, rhist, require_shadow=True):
                t += 2
            fl_mw = t
        ck_recs.append({
            "k": k,
            "n": n,
            "floor": fl,
            "min_code_dist": d_min,
            "griesmer_odd_lb": g_odd,
            "Delta_griesmer_lb": g_odd - fl,
            "floor_MW": fl_mw,
            "Delta_MW_lb": (fl_mw - fl) if fl_mw is not None else None,
        })
        print(
            f"  C^({k}) (n={n:2d}): fl={fl:2d}, d(C)>={d_min:2d}, Griesmer_odd>={g_odd:2d} "
            f"(Delta>={g_odd - fl:+d}), fl_MW={fl_mw}"
        )

    # Fail-closed verification of exact binary-digit-sum Griesmer identity & oddness bound for ALL k = 1..499
    for k in range(1, 500):
        n = 3 * k
        fl = 2 * n + 1
        d_min = 2 * k + 2
        s2_k = k.bit_count()
        m_log = (d_min - 1).bit_length()
        g = griesmer_bound(n, d_min)
        g_odd = g if (g & 1) else g + 1
        exact_even_lb = ((k - s2_k + 1) // 2) * 2
        raw_lb = k - m_log + 1
        even_lb = ((raw_lb + 1) // 2) * 2
        require(g == 7 * k + 1 - s2_k, f"Exact digit-sum Griesmer identity failed at k={k}")
        require(g_odd - fl == exact_even_lb, f"Exact digit-sum Delta_OP5 bound failed at k={k}")
        require(g >= 7 * k + 2 - m_log, f"Logarithmic Griesmer inequality failed at k={k}")
        require(g_odd - fl >= even_lb >= raw_lb, f"Closed-form Delta_OP5 bound failed at k={k}")
    print(
        "  Verified exact binary-digit-sum Griesmer identity g(3k, 2k+2) = 7k + 1 - s_2(k) and "
        "Delta_OP5 >= 2*ceil((k - s_2(k))/2) for ALL k = 1..499 [PASS]."
    )

    fact3 = {
        "field_trace_Ck": ck_recs,
        "griesmer_closed_form_verified_k_max": 499,
        "griesmer_exact_digit_sum_verified_k_max": 499,
        "invariants_n3_to_n7": inv_by_n,
        "line_cubic_sizes_n3_to_n30": line_sizes,
        "macwilliams_closed_form": mw_closed,
        "macwilliams_shadow_necessity": mw_shadow_nec,
        "n6_mw_exact_count": n6_mw_exact,
        "n7_mw_exact_count": n7_mw_exact,
        "n7_unique_qw3_orbit": qw3_orbits[0],
    }
    print("FACT3_JSON: " + json.dumps(fact3, sort_keys=True))
    print("verify_line_cubic_and_defect PASSED.")


if __name__ == "__main__":
    main()
