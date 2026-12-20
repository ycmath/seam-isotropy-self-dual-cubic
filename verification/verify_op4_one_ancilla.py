"""Exact verification of:
1. Exhaustive system-diagonal 1-ancilla Pauli-gadget audit across ALL 1,086 canonical
   X-first words AND ALL 543 canonical Z-first words (= 1,086 total Z-first words by
   verified S-conjugation symmetry, covering all 3,258 non-commuting words in {X,Y,Z}^t
   for t = 2..7, all h >= 0, all n >= 1), proving:
   - Strict +2 non-commuting tax: delta(U) <= t - 2 (max(delta - t) = -2 for t = 3..7)
     across BOTH X/Y-first and Z-first non-commuting words.
   - 100% of maximal stabilizer subspaces are already C_3 (X-first: 0,2,14,34,386,706;
     Z-first canonical: 0,2,4,30,64,570 -> all Z-first: 0,4,8,60,128,1140).
   - Explicit XXYY basis-sensitivity check showing cubic_subs is a deterministic-basis
     statistic while delta and the +2 tax are basis-invariant.
2. Exact 2-ancilla joint AND compute parity-moment lower bound >= 8 via meet-in-the-middle
   search (min y-touching T-count <= 7 is None for both |x0x1, x0x2> and |x0x1, x2x3>).
3. Exhaustive 2-qubit transfer-matrix classifications at (h, rho_G) = (6, 2) and (5, 2)
   across all 512 D_1 matrices each, confirming exotic_flat = 0 AND exact set equality
   of all 36 coupled (6, 2) solutions with the 28 CZ-coupled + 8 (y_1 ^ y_2) parity-wire
   collapse normal forms.

Guardrails:
- Pure Python standard library only (int, zero floats, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1 (explicit require(), zero assert statements).
- Deterministic LF output and machine-readable FACT6_JSON payload.
"""

from __future__ import annotations

from itertools import combinations, product
import json
from typing import Dict, List, Optional, Sequence, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# 1. Exact Ring Z[zeta_8, 1/2]
# ============================================================================

class Z8:
    __slots__ = ("a0", "a1", "a2", "a3", "k")

    def __init__(self, a0: int, a1: int = 0, a2: int = 0, a3: int = 0, k: int = 0) -> None:
        if k < 0:
            shift = -k
            a0 <<= shift
            a1 <<= shift
            a2 <<= shift
            a3 <<= shift
            k = 0
        if a0 == 0 and a1 == 0 and a2 == 0 and a3 == 0:
            self.a0 = 0
            self.a1 = 0
            self.a2 = 0
            self.a3 = 0
            self.k = 0
            return
        if k > 0:
            g = a0 | a1 | a2 | a3
            tz = (g & -g).bit_length() - 1
            if tz > 0:
                red = tz if tz < k else k
                a0 >>= red
                a1 >>= red
                a2 >>= red
                a3 >>= red
                k -= red
        self.a0 = a0
        self.a1 = a1
        self.a2 = a2
        self.a3 = a3
        self.k = k

    def is_zero(self) -> bool:
        return self.a0 == 0 and self.a1 == 0 and self.a2 == 0 and self.a3 == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Z8):
            return False
        return (
            self.k == other.k
            and self.a0 == other.a0
            and self.a1 == other.a1
            and self.a2 == other.a2
            and self.a3 == other.a3
        )

    def __neg__(self) -> "Z8":
        return Z8(-self.a0, -self.a1, -self.a2, -self.a3, self.k)

    def __add__(self, other: "Z8") -> "Z8":
        if self.k == other.k:
            return Z8(self.a0 + other.a0, self.a1 + other.a1, self.a2 + other.a2, self.a3 + other.a3, self.k)
        if self.k > other.k:
            s = self.k - other.k
            return Z8(
                self.a0 + (other.a0 << s),
                self.a1 + (other.a1 << s),
                self.a2 + (other.a2 << s),
                self.a3 + (other.a3 << s),
                self.k,
            )
        s = other.k - self.k
        return Z8(
            (self.a0 << s) + other.a0,
            (self.a1 << s) + other.a1,
            (self.a2 << s) + other.a2,
            (self.a3 << s) + other.a3,
            other.k,
        )

    def __sub__(self, other: "Z8") -> "Z8":
        return self + (-other)

    def __mul__(self, other: "Z8") -> "Z8":
        a0, a1, a2, a3 = self.a0, self.a1, self.a2, self.a3
        b0, b1, b2, b3 = other.a0, other.a1, other.a2, other.a3
        return Z8(
            a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
            self.k + other.k,
        )

    def scale_pow2(self, shift: int) -> "Z8":
        if self.is_zero():
            return Z8_ZERO
        return Z8(self.a0, self.a1, self.a2, self.a3, self.k - shift)

    def mul_omega(self, power: int) -> "Z8":
        p = power & 7
        if p == 0:
            return self
        a0, a1, a2, a3, k = self.a0, self.a1, self.a2, self.a3, self.k
        if p == 1:
            return Z8(-a3, a0, a1, a2, k)
        if p == 2:
            return Z8(-a2, -a3, a0, a1, k)
        if p == 3:
            return Z8(-a1, -a2, -a3, a0, k)
        if p == 4:
            return Z8(-a0, -a1, -a2, -a3, k)
        if p == 5:
            return Z8(a3, -a0, -a1, -a2, k)
        if p == 6:
            return Z8(a2, a3, -a0, -a1, k)
        return Z8(a1, a2, a3, -a0, k)

    def conj(self) -> "Z8":
        return Z8(self.a0, -self.a3, -self.a2, -self.a1, self.k)

    def norm_sq(self) -> "Z8":
        return self * self.conj()

    def as_omega_power(self) -> Optional[int]:
        if self.k != 0:
            return None
        return OMEGA_TUPLE_TO_POW.get((self.a0, self.a1, self.a2, self.a3))


Z8_ZERO = Z8(0, 0, 0, 0, 0)
Z8_ONE = Z8(1, 0, 0, 0, 0)
Z8_SQRT2 = Z8(0, 1, 0, -1, 0)
Z8_INV_SQRT2 = Z8(0, 1, 0, -1, 1)
OMEGA_POWERS = tuple(
    Z8(
        1 if p == 0 else (-1 if p == 4 else 0),
        1 if p == 1 else (-1 if p == 5 else 0),
        1 if p == 2 else (-1 if p == 6 else 0),
        1 if p == 3 else (-1 if p == 7 else 0),
        0,
    )
    for p in range(8)
)
OMEGA_TUPLE_TO_POW: Dict[Tuple[int, int, int, int], int] = {
    (z.a0, z.a1, z.a2, z.a3): p for p, z in enumerate(OMEGA_POWERS)
}

HALF_1_P_W = (Z8_ONE + OMEGA_POWERS[1]).scale_pow2(-1)
HALF_1_M_W = (Z8_ONE - OMEGA_POWERS[1]).scale_pow2(-1)
I_UNIT = OMEGA_POWERS[2]


def make_tp_mat(axis: str, sign: int) -> Tuple[Tuple[Z8, Z8], Tuple[Z8, Z8]]:
    a = HALF_1_P_W
    b = HALF_1_M_W if sign == 1 else -HALF_1_M_W
    if axis == "Z":
        return ((a + b, Z8_ZERO), (Z8_ZERO, a - b))
    if axis == "X":
        return ((a, b), (b, a))
    if axis == "Y":
        return ((a, -(b * I_UNIT)), (b * I_UNIT, a))
    raise ValueError(axis)


TP_MATS = {(ax, sgn): make_tp_mat(ax, sgn) for ax in ("X", "Y", "Z") for sgn in (1, -1)}


def apply_2x2(m: Tuple[Tuple[Z8, Z8], Tuple[Z8, Z8]], v: Tuple[Z8, Z8]) -> Tuple[Z8, Z8]:
    return (m[0][0] * v[0] + m[0][1] * v[1], m[1][0] * v[0] + m[1][1] * v[1])


def classify_1q_stabilizer(v: Tuple[Z8, Z8]) -> Optional[Tuple[int, int, int]]:
    v0, v1 = v
    if v1.is_zero():
        p = v0.as_omega_power()
        return (0, 0, p) if p is not None else None
    if v0.is_zero():
        p = v1.as_omega_power()
        return (0, 1, p) if p is not None else None
    p0 = (v0 * Z8_SQRT2).as_omega_power()
    if p0 is None:
        return None
    p1 = (v1 * Z8_SQRT2).as_omega_power()
    if p1 is None:
        return None
    diff = (p1 - p0) & 7
    if diff == 0:
        return (1, 0, p0)
    if diff == 4:
        return (1, 1, p0)
    if diff == 2:
        return (2, 0, p0)
    if diff == 6:
        return (2, 1, p0)
    return None


# ============================================================================
# 2. Exhaustive 1-Ancilla Pauli-Gadget Audit (t = 2..7, 1,086 Canonical Words)
# ============================================================================

def canonical_axis_words(t: int) -> List[Tuple[str, ...]]:
    words: List[Tuple[str, ...]] = []
    for rest in product(("X", "Y", "Z"), repeat=t - 1):
        w = ("X",) + rest
        if all(c == "X" for c in w):
            continue
        words.append(w)
    return words


def find_maximal_affine_subspaces(pts_with_bit: Dict[int, Tuple[int, int]]) -> List[Tuple[int, List[int]]]:
    pts = sorted(pts_with_bit.keys())
    if len(pts) < 4:
        return []
    pt_set = set(pts)
    visited: Set[frozenset[int]] = set()
    maximal: List[Tuple[int, List[int]]] = []

    for s0 in pts:
        b0 = pts_with_bit[s0][0]
        dirs = [p ^ s0 for p in pts if p > s0]

        def dfs(basis: List[int], span_pts: List[int], cand_dirs: List[int]) -> None:
            if len(basis) >= 2:
                maximal.append((s0, list(basis)))
            span_set = set(span_pts)
            for idx, d in enumerate(cand_dirs):
                if (s0 ^ d) in span_set:
                    continue
                bd = pts_with_bit[s0 ^ d][0] ^ b0
                ok = True
                new_pts = []
                for p in span_pts:
                    np = p ^ d
                    if np < s0 or np not in pt_set or pts_with_bit[np][0] != (pts_with_bit[p][0] ^ bd):
                        ok = False
                        break
                    new_pts.append(np)
                if ok:
                    combined = span_pts + new_pts
                    fs = frozenset(combined)
                    if fs in visited:
                        continue
                    visited.add(fs)
                    dfs(basis + [d], combined, cand_dirs[idx + 1:])

        dfs([], [s0], dirs)

    maximal.sort(key=lambda item: len(item[1]), reverse=True)
    kept: List[Tuple[int, List[int]]] = []
    kept_sets: List[Set[int]] = []
    for s0, basis in maximal:
        sp = [s0]
        for b in basis:
            sp.extend([x ^ b for x in sp])
        sp_set = set(sp)
        if not any(sp_set.issubset(ks) for ks in kept_sets):
            kept.append((s0, basis))
            kept_sets.append(sp_set)
    return kept


def exact_delta_c3_table(k: int, gamma: Sequence[int]) -> Tuple[int, bool]:
    dim_k = 1 << k
    coeffs = [v & 7 for v in gamma]
    for bit_i in range(k):
        step = 1 << bit_i
        for mask in range(dim_k):
            if mask & step:
                coeffs[mask] = (coeffs[mask] - coeffs[mask ^ step]) & 7
    m1 = [0] * k
    m2: Dict[Tuple[int, int], int] = {}
    m3: Dict[Tuple[int, int, int], int] = {}
    has_cubic = False
    for mask in range(1, dim_k):
        wt = mask.bit_count()
        c = coeffs[mask]
        require(not (wt >= 4 and c != 0), "Non-C3 deg>=4")
        if wt == 1:
            m1[mask.bit_length() - 1] = c & 1
        elif wt == 2:
            require((c & 1) == 0, "Non-C3 odd quad")
            bits = [i for i in range(k) if (mask >> i) & 1]
            m2[(bits[0], bits[1])] = (c >> 1) & 1
        elif wt == 3:
            require((c & 3) == 0, "Non-C3 cubic")
            bits = [i for i in range(k) if (mask >> i) & 1]
            v3 = (c >> 2) & 1
            m3[(bits[0], bits[1], bits[2])] = v3
            if v3:
                has_cubic = True
    # Canonical residue weight W(s)
    z: Dict[int, int] = {}
    for (i, j, l), v in m3.items():
        if v:
            z[(1 << i) | (1 << j) | (1 << l)] = 1
    for (i, j), v in m2.items():
        acc = v
        for l in range(k):
            if l != i and l != j:
                acc ^= z.get((1 << i) | (1 << j) | (1 << l), 0)
        if acc:
            z[(1 << i) | (1 << j)] = 1
    for i in range(k):
        acc = m1[i]
        for j in range(k):
            if j != i:
                acc ^= z.get((1 << i) | (1 << j), 0)
        for j in range(k):
            if j == i:
                continue
            for l in range(j + 1, k):
                if l == i:
                    continue
                acc ^= z.get((1 << i) | (1 << j) | (1 << l), 0)
        if acc:
            z[1 << i] = 1
    canon_mask = 0
    for y, bit in z.items():
        if bit:
            canon_mask |= 1 << (y - 1)
    best_wt = canon_mask.bit_count()
    # Since RM(k-4, k)* has minimum distance 15 for all k >= 4, best_wt <= 7 is provably exact!
    if k <= 3 or best_wt <= 7:
        return best_wt, has_cubic
    deg = k - 4
    gens = []
    for mon in range(1 << k):
        if mon.bit_count() <= deg:
            gmask = 0
            for y in range(1, dim_k):
                if (y & mon) == mon:
                    gmask |= 1 << (y - 1)
            gens.append(gmask)
    cur = canon_mask
    for step in range(1, 1 << len(gens)):
        idx = (step & -step).bit_length() - 1
        cur ^= gens[idx]
        wt = cur.bit_count()
        if wt < best_wt:
            best_wt = wt
    return best_wt, has_cubic


def verify_1ancilla_audit_t2_to_t7() -> Dict[str, object]:
    by_t: Dict[str, Dict[str, object]] = {}
    total_words = 0
    expected_stab = {2: 0, 3: 2, 4: 14, 5: 34, 6: 386, 7: 706}
    expected_cubic = {2: 0, 3: 0, 4: 0, 5: 5, 6: 23, 7: 223}

    for t in range(2, 8):
        words = canonical_axis_words(t)
        total_words += len(words)
        stab_subs = 0
        c3_subs = 0
        cubic_subs = 0
        max_delta = 0
        max_cubic_delta = 0
        max_excess: Optional[int] = None

        for w in words:
            states: List[Tuple[Z8, Z8]] = [(Z8_ONE, Z8_ZERO)]
            for ax in w:
                m_pos = TP_MATS[(ax, 1)]
                m_neg = TP_MATS[(ax, -1)]
                nxt: List[Tuple[Z8, Z8]] = []
                for v in states:
                    nxt.append(apply_2x2(m_pos, v))
                    nxt.append(apply_2x2(m_neg, v))
                states = nxt

            by_basis: Dict[int, Dict[int, Tuple[int, int]]] = {0: {}, 1: {}, 2: {}}
            for s, v in enumerate(states):
                res = classify_1q_stabilizer(v)
                if res is not None:
                    bid, bit, ph = res
                    by_basis[bid][s] = (bit, ph)

            for bid in (0, 1, 2):
                if len(by_basis[bid]) < 4:
                    continue
                for s0, basis in find_maximal_affine_subspaces(by_basis[bid]):
                    stab_subs += 1
                    k = len(basis)
                    dim_k = 1 << k
                    gamma = [0] * dim_k
                    for u in range(dim_k):
                        pt = s0
                        for j in range(k):
                            if (u >> j) & 1:
                                pt ^= basis[j]
                        gamma[u] = by_basis[bid][pt][1]
                    # Confirm C_3 (all maximal stabilizer subspaces for t<=7 are C_3)
                    d_val, has_cubic = exact_delta_c3_table(k, gamma)
                    c3_subs += 1
                    if has_cubic:
                        cubic_subs += 1
                        if d_val > max_cubic_delta:
                            max_cubic_delta = d_val
                    if d_val > max_delta:
                        max_delta = d_val
                    ex = d_val - t
                    if max_excess is None or ex > max_excess:
                        max_excess = ex
                    require(d_val <= t - 2, f"Strict +2 tax violated at t={t}: word={w}, delta={d_val}")

        require(stab_subs == expected_stab[t] and c3_subs == expected_stab[t], f"t={t} stab/C3 count mismatch")
        require(cubic_subs == expected_cubic[t], f"t={t} cubic count mismatch: {cubic_subs} != {expected_cubic[t]}")
        if t >= 3:
            require(max_excess == -2, f"t={t}: expected max_excess=-2, got {max_excess}")
        by_t[str(t)] = {
            "c3_subs": c3_subs,
            "cubic_subs": cubic_subs,
            "max_cubic_delta": max_cubic_delta,
            "max_delta": max_delta,
            "max_excess": max_excess,
            "stab_subs": stab_subs,
            "words": len(words),
        }
        print(
            f"  t={t}: words={len(words):3d}, stab=C3={c3_subs:3d}, cubic={cubic_subs:3d}, "
            f"max_delta={max_delta}, max_cubic_delta={max_cubic_delta}, max(delta-t)={max_excess} [PASS]"
        )

    require(total_words == 1086, f"Expected 1086 canonical words, got {total_words}")
    return {"by_t": by_t, "total_canonical_words": total_words}


def verify_1ancilla_z_first_and_basis_sensitivity() -> Tuple[Dict[str, object], Dict[str, object]]:
    """Verify A1-12 (Z-first non-commuting words t=2..7 + S-symmetry) and A1-13 (XXYY basis sensitivity)."""
    # 1) Verify exact S-conjugation symmetry on 2x2 gadget matrices:
    # S = diag(1, i) fixes |0>, S T_Z(s) S^dg = T_Z(s), S T_X(s) S^dg = T_Y(s), S T_Y(s) S^dg = T_X(-s).
    def mat_mul_2x2(
        a: Tuple[Tuple[Z8, Z8], Tuple[Z8, Z8]], b: Tuple[Tuple[Z8, Z8], Tuple[Z8, Z8]]
    ) -> Tuple[Tuple[Z8, Z8], Tuple[Z8, Z8]]:
        return (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
        )

    s_mat = ((Z8_ONE, Z8_ZERO), (Z8_ZERO, I_UNIT))
    sdg_mat = ((Z8_ONE, Z8_ZERO), (Z8_ZERO, -I_UNIT))
    for sgn in (1, -1):
        require(mat_mul_2x2(mat_mul_2x2(s_mat, TP_MATS[("Z", sgn)]), sdg_mat) == TP_MATS[("Z", sgn)], "S Z sym")
        require(mat_mul_2x2(mat_mul_2x2(s_mat, TP_MATS[("X", sgn)]), sdg_mat) == TP_MATS[("Y", sgn)], "S X->Y sym")
        require(mat_mul_2x2(mat_mul_2x2(s_mat, TP_MATS[("Y", sgn)]), sdg_mat) == TP_MATS[("X", -sgn)], "S Y->-X sym")

    # 2) Exhaustive Z-first audit across all 543 canonical Z-first words (first non-Z == X),
    # representing all 1,086 Z-first non-commuting words via exact 2-to-1 S-conjugation symmetry.
    expected_canon_words = {2: 1, 3: 4, 4: 13, 5: 40, 6: 121, 7: 364}
    expected_canon_stab = {2: 0, 3: 2, 4: 4, 5: 30, 6: 64, 7: 570}
    z_by_t: Dict[str, Dict[str, object]] = {}
    total_canon_z = 0
    for t in range(2, 8):
        z_words: List[Tuple[str, ...]] = []
        for rest in product(("X", "Y", "Z"), repeat=t - 1):
            w = ("Z",) + rest
            first_nz = next((c for c in w if c != "Z"), None)
            if first_nz == "X":
                z_words.append(w)
        require(len(z_words) == expected_canon_words[t], f"Z-first canon word count mismatch at t={t}")
        total_canon_z += len(z_words)
        stab_subs = 0
        c3_subs = 0
        max_delta = 0
        max_excess: Optional[int] = None

        for w in z_words:
            states: List[Tuple[Z8, Z8]] = [(Z8_ONE, Z8_ZERO)]
            for ax in w:
                m_pos = TP_MATS[(ax, 1)]
                m_neg = TP_MATS[(ax, -1)]
                nxt: List[Tuple[Z8, Z8]] = []
                for v in states:
                    nxt.append(apply_2x2(m_pos, v))
                    nxt.append(apply_2x2(m_neg, v))
                states = nxt

            by_basis: Dict[int, Dict[int, Tuple[int, int]]] = {0: {}, 1: {}, 2: {}}
            for s, v in enumerate(states):
                res = classify_1q_stabilizer(v)
                if res is not None:
                    bid, bit, ph = res
                    by_basis[bid][s] = (bit, ph)

            for bid in (0, 1, 2):
                if len(by_basis[bid]) < 4:
                    continue
                for s0, basis in find_maximal_affine_subspaces(by_basis[bid]):
                    stab_subs += 1
                    k = len(basis)
                    dim_k = 1 << k
                    gamma = [0] * dim_k
                    for u in range(dim_k):
                        pt = s0
                        for j in range(k):
                            if (u >> j) & 1:
                                pt ^= basis[j]
                        gamma[u] = by_basis[bid][pt][1]
                    d_val, _ = exact_delta_c3_table(k, gamma)
                    c3_subs += 1
                    if d_val > max_delta:
                        max_delta = d_val
                    ex = d_val - t
                    if max_excess is None or ex > max_excess:
                        max_excess = ex
                    require(d_val <= t - 2, f"Z-first +2 tax violated at t={t}: word={w}, delta={d_val}")

        require(stab_subs == expected_canon_stab[t] and c3_subs == stab_subs, f"Z-first stab/C3 count mismatch at t={t}")
        if t >= 3:
            require(max_excess == -2, f"Z-first t={t}: expected max_excess=-2, got {max_excess}")
        z_by_t[str(t)] = {
            "all_z_stab_subs": 2 * stab_subs,
            "all_z_words": 2 * len(z_words),
            "c3_subs": c3_subs,
            "canon_words": len(z_words),
            "max_delta": max_delta,
            "max_excess": max_excess,
            "stab_subs": stab_subs,
        }
        print(
            f"  Z-first t={t}: canon_words={len(z_words):3d} (all_Z={2 * len(z_words):3d}), "
            f"canon_stab={stab_subs:3d} (all_Z={2 * stab_subs:4d}), max_delta={max_delta}, max(delta-t)={max_excess} [PASS]"
        )

    require(total_canon_z == 543, f"Expected 543 canonical Z-first words, got {total_canon_z}")

    # 3) A1-13: Explicit basis-sensitivity check on XXYY maximal subspace s0=0, basis [1, 2, 12] vs [3, 1, 12]
    states_xxyy: List[Tuple[Z8, Z8]] = [(Z8_ONE, Z8_ZERO)]
    for ax in ("X", "X", "Y", "Y"):
        mp, mn = TP_MATS[(ax, 1)], TP_MATS[(ax, -1)]
        states_xxyy = [y for v in states_xxyy for y in (apply_2x2(mp, v), apply_2x2(mn, v))]
    stab_b2: Dict[int, int] = {}
    for s, v in enumerate(states_xxyy):
        res = classify_1q_stabilizer(v)
        if res is not None and res[0] == 2:
            stab_b2[s] = res[2]

    def eval_basis(bas: Sequence[int]) -> Tuple[List[int], int, bool]:
        g = []
        for u in range(8):
            pt = 0
            for j in range(3):
                if (u >> j) & 1:
                    pt ^= bas[j]
            require(pt in stab_b2, f"Point {pt} not in XXYY Y-stabilizer set")
            g.append(stab_b2[pt])
        d_val, has_cub = exact_delta_c3_table(3, g)
        return g, d_val, has_cub

    g_b1, d_b1, cub_b1 = eval_basis([1, 2, 12])
    g_b2, d_b2, cub_b2 = eval_basis([3, 1, 12])
    require(g_b1 == [3, 2, 2, 1, 1, 2, 2, 3] and not cub_b1 and d_b1 == 2, f"XXYY basis1 mismatch: {g_b1}, {d_b1}, {cub_b1}")
    require(g_b2 == [3, 1, 2, 2, 1, 3, 2, 2] and cub_b2 and d_b2 == 2, f"XXYY basis2 mismatch: {g_b2}, {d_b2}, {cub_b2}")
    print(
        "  [BASIS SENSITIVITY A1-13] XXYY subspace [1,2,12] (cubic=False) vs [3,1,12] (cubic=True): "
        "invariant delta=2 <= t-2 [EXACT]."
    )

    z_audit = {
        "by_t": z_by_t,
        "s_conjugation_verified": True,
        "total_all_z_words": 2 * total_canon_z,
        "total_canon_z_words": total_canon_z,
        "total_noncommuting_words_all_axes": 2 * 1086 + 2 * total_canon_z,
    }
    basis_sens = {
        "basis1": [1, 2, 12],
        "basis1_delta": d_b1,
        "basis1_has_cubic": cub_b1,
        "basis1_table": g_b1,
        "basis2": [3, 1, 12],
        "basis2_delta": d_b2,
        "basis2_has_cubic": cub_b2,
        "basis2_table": g_b2,
        "word": "XXYY",
    }
    return z_audit, basis_sens


# ============================================================================
# 3. Exact 2-Ancilla Joint AND Lower Bound (>= 8) & (6,2)/(5,2) Transfer Matrices
# ============================================================================

def min_joint_and_compute(
    n_data: int, g1_pairs: List[Tuple[int, int]], g2_pairs: List[Tuple[int, int]], max_t: int
) -> Optional[int]:
    y_parities = [p for p in range(1 << (n_data + 2)) if (p >> n_data) != 0]
    y1, y2 = n_data, n_data + 1
    constraints: List[Tuple[int, int]] = [
        (1 << y1, 0),
        (1 << y2, 0),
        ((1 << y1) | (1 << y2), 0),
    ]
    for i in range(n_data):
        constraints.append(((1 << i) | (1 << y1), 0))
        constraints.append(((1 << i) | (1 << y2), 0))
        constraints.append(((1 << i) | (1 << y1) | (1 << y2), 0))
    g1_set, g2_set = set(g1_pairs), set(g2_pairs)
    for i in range(n_data):
        for j in range(i + 1, n_data):
            constraints.append(((1 << i) | (1 << j) | (1 << y1), 1 if (i, j) in g1_set else 0))
            constraints.append(((1 << i) | (1 << j) | (1 << y2), 1 if (i, j) in g2_set else 0))

    syndromes = []
    for p in y_parities:
        syn = 0
        for c_idx, (amask, _) in enumerate(constraints):
            if (p & amask) == amask:
                syn |= 1 << c_idx
        syndromes.append(syn)
    target_syn = 0
    for c_idx, (_, tbit) in enumerate(constraints):
        if tbit:
            target_syn |= 1 << c_idx

    m = len(y_parities)
    left_max = min(3, max_t)
    left_map: Dict[int, Tuple[int, Tuple[int, ...]]] = {0: (0, ())}
    for k in range(1, left_max + 1):
        for comb in combinations(range(m), k):
            s = 0
            for idx in comb:
                s ^= syndromes[idx]
            if s not in left_map:
                left_map[s] = (k, comb)

    best: Optional[int] = None
    if target_syn in left_map:
        best = left_map[target_syn][0]
    for r in range(1, max_t - left_max + 1):
        if best is not None and r >= best:
            break
        for comb in combinations(range(m), r):
            s = target_syn
            for idx in comb:
                s ^= syndromes[idx]
            if s in left_map:
                tot_k = len(set(left_map[s][1]) ^ set(comb))
                if best is None or tot_k < best:
                    best = tot_k
    return best


def verify_2wire_transfer_matrices() -> Dict[str, Dict[str, object]]:
    half = Z8(1, 0, 0, 0, 1)
    quarter = Z8(1, 0, 0, 0, 2)

    # (h=6, rho_G=2)
    flat_h6 = 0
    prod_h6 = 0
    coupled_h6 = 0
    exotic_h6 = 0
    coupled_triples_h6: Set[Tuple[int, int, int]] = set()
    for a1, a2, a12 in product(range(8), repeat=3):
        u0, u1, u2, u3 = half, half.mul_omega(a1), half.mul_omega(a2), half.mul_omega(a12)
        v = [
            (u0 + u1 + u2 + u3).scale_pow2(-1),
            (u0 - u1 + u2 - u3).scale_pow2(-1),
            (u0 + u1 - u2 - u3).scale_pow2(-1),
            (u0 - u1 - u2 + u3).scale_pow2(-1),
        ]
        if all(x.norm_sq() == quarter for x in v):
            pows = [x.scale_pow2(1).as_omega_power() for x in v]
            if all(p is not None for p in pows):
                flat_h6 += 1
                if ((a12 - a1 - a2) & 7) == 0:
                    prod_h6 += 1
                else:
                    coupled_h6 += 1
                    coupled_triples_h6.add((a1, a2, a12))
            else:
                exotic_h6 += 1
    require(flat_h6 == 40 and prod_h6 == 4 and coupled_h6 == 36 and exotic_h6 == 0, "(6,2) count mismatch")

    # A3-5: Explicit normal-form set-equality certification for ALL 36 coupled (6,2) solutions:
    # (i) 28 CZ-coupled triples (c1 = c2 = 4): {(r, k, r+k+4), (k, r, r+k+4) : r in {0,4}, k in 0..7}
    # (ii) 8 single-parity y_1^y_2 collapse triples (c1 in {2,6}):
    #      CZ_{12} Z_1^{r1} Z_2^{r2} P8(alpha)_{y_1 ^ y_2} for alpha in {1,3}, r1, r2 in {0,1}.
    cz_family: Set[Tuple[int, int, int]] = set()
    for r in (0, 4):
        for k in range(8):
            cz_family.add((r, k, (r + k + 4) & 7))
            cz_family.add((k, r, (r + k + 4) & 7))
    parity_collapse_family: Set[Tuple[int, int, int]] = set()
    for alpha in (1, 3):
        for r1 in (0, 1):
            for r2 in (0, 1):
                t_a1 = (alpha + 4 * r1) & 7
                t_a2 = (alpha + 4 * r2) & 7
                t_a12 = (4 + 4 * (r1 ^ r2)) & 7
                # Verify exact phase law alpha*(y1^y2) + 4*r1*y1 + 4*r2*y2 + 4*y1*y2 (mod 8) on all 4 inputs
                for y1, y2, exp_ph in [(0, 0, 0), (1, 0, t_a1), (0, 1, t_a2), (1, 1, t_a12)]:
                    ph = (alpha * (y1 ^ y2) + 4 * r1 * y1 + 4 * r2 * y2 + 4 * (y1 & y2)) & 7
                    require(ph == exp_ph, "y1^y2 parity collapse phase mismatch")
                parity_collapse_family.add((t_a1, t_a2, t_a12))
    require(len(cz_family) == 28 and len(parity_collapse_family) == 8, "(6,2) normal-form family sizes mismatch")
    require(cz_family.isdisjoint(parity_collapse_family), "(6,2) normal-form families overlap")
    require(coupled_triples_h6 == (cz_family | parity_collapse_family), "(6,2) coupled normal-form set equality failed")

    # (h=5, rho_G=2)
    flat_h5 = 0
    coupled_h5 = 0
    exotic_h5 = 0
    for a1, a2, a12 in product(range(8), repeat=3):
        u0, u1, u2, u3 = half, half.mul_omega(a1), half.mul_omega(a2), half.mul_omega(a12)
        v = [
            (u0 + u1) * Z8_INV_SQRT2,
            (u0 - u1) * Z8_INV_SQRT2,
            (u2 + u3) * Z8_INV_SQRT2,
            (u2 - u3) * Z8_INV_SQRT2,
        ]
        if all(x.norm_sq() == quarter for x in v):
            pows = [x.scale_pow2(1).as_omega_power() for x in v]
            if all(p is not None for p in pows):
                flat_h5 += 1
                p0, p1, p2, p3 = pows  # type: ignore[misc]
                c1 = (a12 - a1 - a2) & 7
                c2 = (((p0 - p3) & 7) - ((p0 - p1) & 7) - ((p0 - p2) & 7)) & 7
                if c1 != 0 or c2 != 0:
                    require(c1 == 4 and c2 == 4, "(5,2) non-Clifford coupling detected")
                    coupled_h5 += 1
            else:
                exotic_h5 += 1
    require(flat_h5 == 32 and coupled_h5 == 16 and exotic_h5 == 0, "(5,2) count mismatch")

    print(
        f"  [(6,2) TRANSFER] 512 D_1 -> {flat_h6} flat ({prod_h6} product, {coupled_h6} coupled = "
        f"28 CZ + 8 y1^y2 collapse exact set equality, exotic_flat={exotic_h6}) [PASS]."
    )
    print(f"  [(5,2) TRANSFER] 512 D_1 -> {flat_h5} flat ({coupled_h5} coupled all CZ c1=c2=4, exotic_flat={exotic_h5}) [PASS].")
    return {
        "h5_rho2": {"coupled": coupled_h5, "exotic_flat": exotic_h5, "flat": flat_h5, "space": 512},
        "h6_rho2": {
            "coupled": coupled_h6,
            "cz_coupled_normal_form": len(cz_family),
            "exotic_flat": exotic_h6,
            "flat": flat_h6,
            "normal_form_set_equal": True,
            "parity_collapse_normal_form": len(parity_collapse_family),
            "product": prod_h6,
            "space": 512,
        },
    }


def main() -> None:
    print("=== [1] EXHAUSTIVE 1-ANCILLA SYSTEM-DIAGONAL PAULI-GADGET AUDIT (t = 2..7, X-FIRST 1,086 WORDS) ===")
    audit1 = verify_1ancilla_audit_t2_to_t7()

    print("\n=== [2] EXHAUSTIVE Z-FIRST 1-ANCILLA AUDIT (543 CANON = 1,086 ALL-Z) & BASIS SENSITIVITY ===")
    z_audit, basis_sens = verify_1ancilla_z_first_and_basis_sensitivity()

    print("\n=== [3] 2-ANCILLA JOINT AND COMPUTE PARITY-MOMENT LOWER BOUND (>= 8) ===")
    res_shared = min_joint_and_compute(3, [(0, 1)], [(0, 2)], max_t=7)
    res_disjoint = min_joint_and_compute(4, [(0, 1)], [(2, 3)], max_t=7)
    require(res_shared is None and res_disjoint is None, f"2-ancilla AND <= 7 hit: {res_shared}, {res_disjoint}")
    print("  Verified min y-touching T-count <= 7 is None for both |x0x1, x0x2> and |x0x1, x2x3> (lb >= 8) [PASS].")

    print("\n=== [4] EXHAUSTIVE 2-QUBIT TRANSFER MATRICES AT (6, 2) AND (5, 2) ===")
    tm2 = verify_2wire_transfer_matrices()

    fact6 = {
        "basis_sensitivity_xxyy": basis_sens,
        "one_ancilla_audit": audit1,
        "one_ancilla_z_first_audit": z_audit,
        "two_ancilla_joint_and": {
            "disjoint_min_le7": res_disjoint,
            "lower_bound": 8,
            "shared_min_le7": res_shared,
        },
        "two_wire_transfer": tm2,
    }
    print("FACT6_JSON: " + json.dumps(fact6, sort_keys=True))
    print("verify_op4_one_ancilla PASSED.")


if __name__ == "__main__":
    main()
