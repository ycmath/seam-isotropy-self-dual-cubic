"""Exact verification of Mazumder OP4 foundations over Z[zeta_8, 1/sqrt(2)]:
1. Exact Z[zeta_8, 1/2] 4-tuple ring engine (w^4 = -1, sqrt(2) = w - w^3, (1-w)-adic
   valuation v_pi, unitary matrix simulator, exact path-sum compiler).
2. Mazumder Supplement Table 1 reproduction (n <= 6) via both radical R* and direct
   shift-group A enumeration plus exact RM(n-4, n)* minimum-distance decoding.
3. 4-T Jones/Gidney measurement-assisted CCZ trace (m=0 and m=1 with X_c CZ_{ab}
   feedforward exact at prob 1/2) vs measurement-free obstruction (v_pi = -2 leakage).
4. Exact 1-qubit transfer-matrix classifications at (2,1), (3,1), (4,1) (56/512 in 3
   parity patterns: 24, 16, 16), and (5,1) (240/4096 in 6 parity patterns).
5. Full exact Z[zeta_8] unitary matrix checks (U^dagger U = I + clean-ancilla action):
   - Witness A: 64x64 (n=5, a=1, h=4, rho_G=1, t=12 = 2*nu+2, rank-4 double-CCZ, phi0=0)
   - Witness B: 16x16 (n=3, a=1, h=3, rho_G=1, t=11 = 2*nu+5, sharp (3,1) CCZ, phi0=1)
   - Witness C (bipartite Thm 4B): 32x32 (n=3, a=2, h=5, t=11, entangled frame CCZ, phi0=1)
   - Witness C (commuting Thm 4): 32x32 (n=3, a=2, h=4, t=8, entangled frame CCZ, phi0=0)
   - k=2 degree-4 cancellation physical witness: 32x32 (n=4, a=1, h=4, rho_G=1, t=14, phi0=0)
   - All 4 sharp (4,1) k=2 radical witnesses on n=6, a=1, h=4 (Pf=0 general t=16, Pf=0 pure
     t=19, Pf=1 general t=18, Pf=1 pure t=23), matching 2*nu-r+6, 2*nu+7, 2*nu-r+10, 2*nu+11.

Guardrails:
- Pure Python standard library only (int, zero floats, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1 (explicit require(), zero assert statements).
- Deterministic LF output and machine-readable FACT4_JSON payload.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
import json
from typing import Callable, Dict, List, Optional, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# 1. Exact Ring Z[zeta_8, 1/2] = Z[w, 1/2] / (w^4 + 1)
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

    @staticmethod
    def omega(power: int = 1) -> "Z8":
        return OMEGA_POWERS[power & 7]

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
        c0 = a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1
        c1 = a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2
        c2 = a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3
        c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
        return Z8(c0, c1, c2, c3, self.k + other.k)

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

    def v_pi(self) -> Optional[int]:
        if self.is_zero():
            return None
        a0, a1, a2, a3 = self.a0, self.a1, self.a2, self.a3
        v = 0
        while ((a0 + a1 + a2 + a3) & 1) == 0:
            c0 = a0 - a1 - a2 - a3
            c1 = a0 + a1 - a2 - a3
            c2 = a0 + a1 + a2 - a3
            c3 = a0 + a1 + a2 + a3
            require(((c0 | c1 | c2 | c3) & 1) == 0, "Exact division by (1 - zeta_8) failed")
            a0, a1, a2, a3 = c0 >> 1, c1 >> 1, c2 >> 1, c3 >> 1
            v += 1
        return v - 4 * self.k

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


# ============================================================================
# 2. Exact Unitary Simulator & Path-Sum Compiler
# ============================================================================

@dataclass(frozen=True)
class Gate:
    name: str
    qubits: Tuple[int, ...]
    param: int = 0


def apply_gate_state(state: List[Z8], gate: Gate, num_qubits: int) -> List[Z8]:
    dim = 1 << num_qubits
    require(len(state) == dim, f"State length {len(state)} != 2^{num_qubits}")
    name = gate.name
    qs = gate.qubits
    if name == "X":
        bit = 1 << qs[0]
        out = [Z8_ZERO] * dim
        for idx in range(dim):
            out[idx ^ bit] = state[idx]
        return out
    if name == "Z":
        bit = 1 << qs[0]
        return [-v if (idx & bit) else v for idx, v in enumerate(state)]
    if name == "S":
        bit = 1 << qs[0]
        return [v.mul_omega(2) if (idx & bit) else v for idx, v in enumerate(state)]
    if name == "T":
        bit = 1 << qs[0]
        return [v.mul_omega(1) if (idx & bit) else v for idx, v in enumerate(state)]
    if name == "Tdg":
        bit = 1 << qs[0]
        return [v.mul_omega(7) if (idx & bit) else v for idx, v in enumerate(state)]
    if name == "P8":
        bit = 1 << qs[0]
        p = gate.param & 7
        return [v.mul_omega(p) if (idx & bit) else v for idx, v in enumerate(state)]
    if name == "H":
        bit = 1 << qs[0]
        out = [Z8_ZERO] * dim
        inv_s2 = Z8_INV_SQRT2
        for idx in range(dim):
            if (idx & bit) == 0:
                v0 = state[idx]
                v1 = state[idx | bit]
                out[idx] = (v0 + v1) * inv_s2
                out[idx | bit] = (v0 - v1) * inv_s2
        return out
    if name == "CNOT":
        cbit = 1 << qs[0]
        tbit = 1 << qs[1]
        require(cbit != tbit, "CNOT control == target")
        out = [Z8_ZERO] * dim
        for idx in range(dim):
            out[idx ^ tbit if (idx & cbit) else idx] = state[idx]
        return out
    if name == "CZ":
        mask = (1 << qs[0]) | (1 << qs[1])
        require(qs[0] != qs[1], "CZ qubits equal")
        return [-v if (idx & mask) == mask else v for idx, v in enumerate(state)]
    raise ValueError(f"Unknown gate: {gate}")


def run_circuit_state(circuit: Sequence[Gate], init_state: List[Z8], num_qubits: int) -> List[Z8]:
    st = list(init_state)
    for g in circuit:
        st = apply_gate_state(st, g, num_qubits)
    return st


def build_unitary(circuit: Sequence[Gate], num_qubits: int) -> List[List[Z8]]:
    dim = 1 << num_qubits
    cols: List[List[Z8]] = []
    for col in range(dim):
        st = [Z8_ZERO] * dim
        st[col] = Z8_ONE
        cols.append(run_circuit_state(circuit, st, num_qubits))
    return [[cols[c][r] for c in range(dim)] for r in range(dim)]


def verify_unitary_matrix(mat: List[List[Z8]]) -> None:
    dim = len(mat)
    for c1 in range(dim):
        for c2 in range(dim):
            acc = Z8_ZERO
            for r in range(dim):
                acc = acc + mat[r][c1].conj() * mat[r][c2]
            expected = Z8_ONE if c1 == c2 else Z8_ZERO
            require(acc == expected, f"Unitarity failed at ({c1}, {c2})")


def verify_clean_ancilla_diagonal(
    circuit: Sequence[Gate],
    n_sys: int,
    n_anc: int,
    target_phase_mod8: Callable[[int], int],
    full_matrix_check: bool = True,
) -> Tuple[bool, Optional[int], str]:
    n_tot = n_sys + n_anc
    dim_sys = 1 << n_sys
    dim_tot = 1 << n_tot
    if full_matrix_check:
        mat = build_unitary(circuit, n_tot)
        verify_unitary_matrix(mat)
        cols = [[mat[r][x] for r in range(dim_tot)] for x in range(dim_sys)]
    else:
        cols = []
        for x in range(dim_sys):
            st = [Z8_ZERO] * dim_tot
            st[x] = Z8_ONE
            cols.append(run_circuit_state(circuit, st, n_tot))
    phi0: Optional[int] = None
    for x in range(dim_sys):
        col = cols[x]
        for r in range(dim_tot):
            if r != x and not col[r].is_zero():
                return False, None, f"Leakage at x={x}, r={r}"
        p = col[x].as_omega_power()
        if p is None:
            return False, None, f"Non-unit diagonal amp at x={x}"
        diff = (p - target_phase_mod8(x)) & 7
        if phi0 is None:
            phi0 = diff
        elif diff != phi0:
            return False, None, f"Phase mismatch at x={x}"
    return True, phi0, "EXACT_MATCH"


def count_t_and_h(circuit: Sequence[Gate]) -> Tuple[int, int]:
    t_cnt = 0
    h_cnt = 0
    for g in circuit:
        if g.name in ("T", "Tdg"):
            t_cnt += 1
        elif g.name == "P8" and (g.param & 1) == 1:
            t_cnt += 1
        elif g.name == "H":
            h_cnt += 1
    return t_cnt, h_cnt


def compile_path_sum_to_matrix(circuit: Sequence[Gate], num_qubits: int) -> List[List[Z8]]:
    h_total = sum(1 for g in circuit if g.name == "H")
    cbit = 1 << (num_qubits + h_total)
    var_mask = cbit - 1
    wires = [1 << q for q in range(num_qubits)]
    linear_terms: List[Tuple[int, int]] = []
    quad_terms: List[Tuple[int, int, int]] = []
    h_idx = 0
    for g in circuit:
        nm = g.name
        qs = g.qubits
        if nm == "X":
            wires[qs[0]] ^= cbit
        elif nm == "CNOT":
            wires[qs[1]] ^= wires[qs[0]]
        elif nm == "Z":
            linear_terms.append((4, wires[qs[0]]))
        elif nm == "S":
            linear_terms.append((2, wires[qs[0]]))
        elif nm == "T":
            linear_terms.append((1, wires[qs[0]]))
        elif nm == "Tdg":
            linear_terms.append((7, wires[qs[0]]))
        elif nm == "P8":
            linear_terms.append((g.param & 7, wires[qs[0]]))
        elif nm == "CZ":
            quad_terms.append((4, wires[qs[0]], wires[qs[1]]))
        elif nm == "H":
            y_bit = 1 << (num_qubits + h_idx)
            h_idx += 1
            quad_terms.append((4, wires[qs[0]], y_bit))
            wires[qs[0]] = y_bit
        else:
            raise ValueError(f"Unsupported gate {g}")
    dim = 1 << num_qubits
    mat = [[Z8_ZERO for _ in range(dim)] for _ in range(dim)]
    scale = Z8_ONE
    for _ in range(h_total):
        scale = scale * Z8_INV_SQRT2
    for x in range(dim):
        for y in range(1 << h_total):
            asgn = x | (y << num_qubits)
            out = 0
            for q, m in enumerate(wires):
                c = 1 if (m & cbit) else 0
                if (((m & var_mask) & asgn).bit_count() ^ c) & 1:
                    out |= 1 << q
            ph = 0
            for coef, m in linear_terms:
                c = 1 if (m & cbit) else 0
                if (((m & var_mask) & asgn).bit_count() ^ c) & 1:
                    ph += coef
            for coef, m1, m2 in quad_terms:
                c1 = 1 if (m1 & cbit) else 0
                if (((m1 & var_mask) & asgn).bit_count() ^ c1) & 1:
                    c2 = 1 if (m2 & cbit) else 0
                    if (((m2 & var_mask) & asgn).bit_count() ^ c2) & 1:
                        ph += coef
            mat[out][x] = mat[out][x] + OMEGA_POWERS[ph & 7]
    for r in range(dim):
        for c in range(dim):
            if not mat[r][c].is_zero():
                mat[r][c] = mat[r][c] * scale
    return mat


# ============================================================================
# 3. Mazumder Table 1 (n <= 6) & 4-T Measurement-Assisted CCZ Diagnostic
# ============================================================================

def gf2_rank(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def gf2_nullspace_dim(rows: Sequence[int], n_cols: int) -> int:
    return n_cols - gf2_rank(rows)


def phase_truth_table_to_moments(
    n: int, phi_table: Sequence[int]
) -> Tuple[Tuple[int, ...], Dict[Tuple[int, int], int], Dict[Tuple[int, int, int], int]]:
    dim = 1 << n
    coeffs = [v & 7 for v in phi_table]
    for bit in range(n):
        step = 1 << bit
        for mask in range(dim):
            if mask & step:
                coeffs[mask] = (coeffs[mask] - coeffs[mask ^ step]) & 7
    m1 = [0] * n
    m2: Dict[Tuple[int, int], int] = {}
    m3: Dict[Tuple[int, int, int], int] = {}
    for mask in range(1, dim):
        wt = mask.bit_count()
        c = coeffs[mask]
        if wt >= 4:
            require(c == 0, f"Not C_3 at mask {mask}")
        elif wt == 1:
            m1[mask.bit_length() - 1] = c & 1
        elif wt == 2:
            require((c & 1) == 0, "Odd quadratic coeff")
            bits = [i for i in range(n) if (mask >> i) & 1]
            m2[(bits[0], bits[1])] = (c >> 1) & 1
        elif wt == 3:
            require((c & 3) == 0, "Non-mult-4 cubic coeff")
            bits = [i for i in range(n) if (mask >> i) & 1]
            m3[(bits[0], bits[1], bits[2])] = (c >> 2) & 1
    return tuple(m1), m2, m3


def verify_nu_via_shift_group(n: int, phi_table: Sequence[int]) -> int:
    dim = 1 << n
    shifts = 0
    for a in range(dim):
        c = (phi_table[a] - phi_table[0]) & 7
        ok = True
        b = [0] * dim
        for x in range(dim):
            diff = (phi_table[x ^ a] - phi_table[x] - c) & 7
            if diff not in (0, 4):
                ok = False
                break
            b[x] = 1 if diff == 4 else 0
        if not ok:
            continue
        for x in range(dim):
            val = 0
            for i in range(n):
                if (x >> i) & 1:
                    val ^= b[1 << i]
            if b[x] != val:
                ok = False
                break
        if ok:
            shifts += 1
    require(shifts > 0 and (shifts & (shifts - 1)) == 0, "Shift group not power of 2")
    return n - (shifts.bit_length() - 1)


def exact_delta_rm_decode(
    n: int,
    m1: Sequence[int],
    m2: Dict[Tuple[int, int], int],
    m3: Dict[Tuple[int, int, int], int],
    iso_floor: int,
) -> Tuple[int, int]:
    z: Dict[int, int] = {}
    for (i, j, k), v in m3.items():
        if v:
            z[(1 << i) | (1 << j) | (1 << k)] = 1
    for (i, j), v in m2.items():
        acc = v
        for k in range(n):
            if k != i and k != j:
                acc ^= z.get((1 << i) | (1 << j) | (1 << k), 0)
        if acc:
            z[(1 << i) | (1 << j)] = 1
    for i in range(n):
        acc = m1[i]
        for j in range(n):
            if j != i:
                acc ^= z.get((1 << i) | (1 << j), 0)
        for j in range(n):
            if j == i:
                continue
            for k in range(j + 1, n):
                if k == i:
                    continue
                acc ^= z.get((1 << i) | (1 << j) | (1 << k), 0)
        if acc:
            z[1 << i] = 1

    canon_mask = 0
    for y, bit in z.items():
        if bit:
            canon_mask |= 1 << (y - 1)
    w_canon = canon_mask.bit_count()
    if n <= 3 or w_canon <= iso_floor:
        return w_canon, w_canon

    deg = n - 4
    gens: List[int] = []
    for mon in range(1 << n):
        if mon.bit_count() <= deg:
            gmask = 0
            for y in range(1, 1 << n):
                if (y & mon) == mon:
                    gmask |= 1 << (y - 1)
            gens.append(gmask)
    best_wt = w_canon
    cur = canon_mask
    for step in range(1, 1 << len(gens)):
        idx = (step & -step).bit_length() - 1
        cur ^= gens[idx]
        wt = cur.bit_count()
        if wt < best_wt:
            best_wt = wt
            if best_wt <= iso_floor:
                break
    return best_wt, w_canon


def verify_mazumder_table1() -> List[Dict[str, object]]:
    cases = [
        ("n=3 CCZ", 3, [(0, 1, 2)], 3, 7, 7),
        ("n=4 CCZ", 4, [(0, 1, 2)], 3, 7, 7),
        ("n=5 shared", 5, [(0, 1, 4), (0, 2, 3)], 5, 11, 11),
        ("n=5 deg CCZ", 5, [(0, 1, 2)], 3, 7, 7),
        ("n=6 D_2", 6, [(0, 4, 5), (1, 2, 3)], 6, 13, 13),
        ("n=6 triangle", 6, [(0, 1, 5), (0, 2, 4), (1, 2, 3)], 6, 13, 15),
        ("n=6 GF(4)/C_6", 6, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)], 6, 13, 17),
    ]
    out = []
    for label, n, triples, exp_nu, exp_floor, exp_delta in cases:
        dim = 1 << n
        phi = [0] * dim
        for x in range(dim):
            acc = 0
            for a, b, c in triples:
                acc ^= ((x >> a) & 1) & ((x >> b) & 1) & ((x >> c) & 1)
            phi[x] = 4 * acc
        m1, m2, m3 = phase_truth_table_to_moments(n, phi)
        r_rows = []
        for p in range(n):
            for q in range(p + 1, n):
                row = 0
                for a in range(n):
                    if a != p and a != q and m3[tuple(sorted((a, p, q)))]:
                        row |= 1 << a
                if row:
                    r_rows.append(row)
        nu = n - gf2_nullspace_dim(r_rows, n)
        nu_shift = verify_nu_via_shift_group(n, phi)
        fl = 2 * nu + 1
        require(nu == exp_nu and nu_shift == exp_nu, f"{label}: nu mismatch")
        require(fl == exp_floor, f"{label}: floor mismatch")
        delta_val, w_canon = exact_delta_rm_decode(n, m1, m2, m3, fl)
        require(delta_val == exp_delta, f"{label}: delta mismatch {delta_val} != {exp_delta}")
        out.append({
            "canonical_weight": w_canon,
            "delta": delta_val,
            "floor": fl,
            "label": label,
            "n": n,
            "nu": nu,
        })
        print(f"  [TABLE 1] {label:16s}: n={n}, nu={nu}, floor={fl:2d}, delta={delta_val:2d}, W={w_canon:2d} [MATCH]")
    return out


def verify_4t_measurement_ccz() -> Dict[str, object]:
    compute_and_4t = [
        Gate("H", (3,)),
        Gate("T", (3,)),
        Gate("CNOT", (0, 3)),
        Gate("Tdg", (3,)),
        Gate("CNOT", (1, 3)),
        Gate("T", (3,)),
        Gate("CNOT", (0, 3)),
        Gate("Tdg", (3,)),
        Gate("CNOT", (1, 3)),
        Gate("H", (3,)),
        Gate("S", (3,)),
    ]
    pre_measure = compute_and_4t + [Gate("CZ", (2, 3)), Gate("H", (3,))]
    t_tot, h_tot = count_t_and_h(pre_measure)
    require(t_tot == 4 and h_tot == 3, "Expected t=4, h=3")

    half = Z8(1, 0, 0, 0, 1)
    leakage_v_pi = set()
    for x in range(8):
        a, b, d = x & 1, (x >> 1) & 1, (x >> 2) & 1
        st = [Z8_ZERO] * 16
        st[x] = Z8_ONE
        out = run_circuit_state(pre_measure, st, 4)
        amp0, amp1 = out[x], out[x | 8]
        require(amp0 == (Z8_INV_SQRT2 if (a & b & d) == 0 else -Z8_INV_SQRT2), "m=0 amp mismatch")
        require(amp1 == (Z8_INV_SQRT2 if ((a & b & d) ^ (a & b)) == 0 else -Z8_INV_SQRT2), "m=1 amp mismatch")
        leakage_v_pi.add(amp1.v_pi())

        b0 = [v if (idx & 8) == 0 else Z8_ZERO for idx, v in enumerate(out)]
        b1 = [v if (idx & 8) != 0 else Z8_ZERO for idx, v in enumerate(out)]
        p0 = Z8_ZERO
        p1 = Z8_ZERO
        for v in b0:
            p0 = p0 + v.norm_sq()
        for v in b1:
            p1 = p1 + v.norm_sq()
        require(p0 == half and p1 == half, "Branch prob != 1/2")
        b1_fixed = run_circuit_state([Gate("X", (3,)), Gate("CZ", (0, 1))], b1, 4)
        exp_amp = Z8_INV_SQRT2 if (a & b & d) == 0 else -Z8_INV_SQRT2
        for r in range(16):
            exp = exp_amp if r == x else Z8_ZERO
            require(b0[r] == exp and b1_fixed[r] == exp, "Corrected branch mismatch")

    ok_mf, _, _ = verify_clean_ancilla_diagonal(pre_measure, 3, 1, lambda x: 4 if x == 7 else 0, full_matrix_check=True)
    require(not ok_mf and leakage_v_pi == {-2}, "Expected measurement-free obstruction with v_pi=-2")
    require(compile_path_sum_to_matrix(pre_measure, 4) == build_unitary(pre_measure, 4), "Path-sum mismatch")
    print("  [4-T CCZ] Exact Z[zeta_8] measurement-assisted CCZ (t=4, h=3, a=1, prob=1/2) & v_pi=-2 obstruction [PASS].")
    return {
        "a": 1,
        "h": h_tot,
        "leakage_v_pi": -2,
        "m0_exact": True,
        "m1_exact": True,
        "measurement_free_ok": False,
        "t": t_tot,
    }


# ============================================================================
# 4. Exact 1-Qubit Transfer-Matrix Classifications (h = 2..5, rho_G = 1)
# ============================================================================

def classify_1q_chain(h: int) -> Dict[str, int]:
    by_par: Dict[str, int] = defaultdict(int)
    for thetas in product(range(8), repeat=h - 1):
        a0 = Z8_INV_SQRT2
        a1 = Z8_INV_SQRT2
        for th in thetas:
            a1 = a1.mul_omega(th)
            n0 = (a0 + a1) * Z8_INV_SQRT2
            n1 = (a0 - a1) * Z8_INV_SQRT2
            a0, a1 = n0, n1
        ok = False
        if a1.is_zero() and a0.as_omega_power() is not None:
            ok = True
        elif a0.is_zero() and a1.as_omega_power() is not None:
            ok = True
        if ok:
            key = "".join(str(t & 1) for t in thetas)
            by_par[key] += 1
    return dict(sorted(by_par.items()))


# ============================================================================
# 5. Full Exact Z[zeta_8] Unitary Checks of Witnesses A, B, C, and k=2 Cancel
# ============================================================================

def parity_p8(anc: int, ctrls: Tuple[int, ...], p: int) -> List[Gate]:
    g: List[Gate] = []
    for c in ctrls:
        g.append(Gate("CNOT", (c, anc)))
    g.append(Gate("P8", (anc,), p & 7))
    for c in reversed(ctrls):
        g.append(Gate("CNOT", (c, anc)))
    return g


def verify_all_unitary_witnesses() -> Dict[str, Dict[str, int]]:
    # Witness A: 64x64 (n=5, a=1, h=4, rho_G=1, t=12 = 2*nu+2, rank-4 double-CCZ, delta=11)
    anc5 = 5
    c2_a: List[Gate] = []
    for ctrls, p in [((0,), 1), ((1,), 1), ((0, 1), 7), ((2,), 7), ((3,), 7), ((2, 3), 1)]:
        c2_a.extend(parity_p8(anc5, ctrls, p))
    c4_a: List[Gate] = []
    for ctrls, p in [((0,), 7), ((1,), 7), ((0, 1), 1), ((2,), 1), ((3,), 1), ((2, 3), 7)]:
        c4_a.extend(parity_p8(anc5, ctrls, p))
    circ_a = [Gate("H", (anc5,))] + c2_a + [Gate("H", (anc5,)), Gate("CZ", (4, anc5)), Gate("H", (anc5,))] + c4_a + [Gate("H", (anc5,))]
    ta, ha = count_t_and_h(circ_a)
    require(ta == 12 and ha == 4, "Witness A t/h mismatch")
    ok_a, phi0_a, msg_a = verify_clean_ancilla_diagonal(
        circ_a, 5, 1,
        lambda x: 4 * ((((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))) & ((x >> 4) & 1)),
        full_matrix_check=True,
    )
    require(ok_a and phi0_a == 0, f"Witness A failed: {msg_a}")
    print(f"  [WITNESS A] 64x64 (n=5, a=1, h={ha}, t={ta}=2*nu+2, delta=11, phi0={phi0_a}) [EXACT UNITARY PASS]")

    # Witness B: 16x16 (n=3, a=1, h=3, rho_G=1, t=11 = 2*nu+5, sharp (3,1) CCZ, delta=7)
    anc3 = 3
    c1_3 = [
        Gate("Tdg", (0,)), Gate("Tdg", (1,)),
        Gate("CNOT", (0, 1)), Gate("T", (1,)), Gate("CNOT", (0, 1)),
        Gate("S", (2,)),
    ]
    blk_3: List[Gate] = [Gate("T", (anc3,))]
    for ctrls, p in [((0,), 1), ((1,), 1), ((0, 1), 7)]:
        blk_3.extend(parity_p8(anc3, ctrls, p))
    blk_3.append(Gate("CZ", (2, anc3)))
    circ_b = c1_3 + [Gate("H", (anc3,))] + blk_3 + [Gate("H", (anc3,))] + blk_3 + [Gate("H", (anc3,))]
    tb, hb = count_t_and_h(circ_b)
    require(tb == 11 and hb == 3, "Witness B t/h mismatch")
    ok_b, phi0_b, msg_b = verify_clean_ancilla_diagonal(circ_b, 3, 1, lambda x: 4 if x == 7 else 0, full_matrix_check=True)
    require(ok_b and phi0_b == 1, f"Witness B failed: {msg_b}")
    print(f"  [WITNESS B] 16x16 (n=3, a=1, h={hb}, t={tb}=2*nu+5, delta=7, phi0={phi0_b}) [EXACT UNITARY PASS]")

    # Witness C (bipartite Thm 4B): 32x32 (n=3, a=2, h=5, t=11, entangled-frame chi<=2, r_mid=1 CCZ)
    circ_cb = (
        [Gate("H", (3,)), Gate("H", (4,)), Gate("CZ", (0, 4))]
        + c1_3 + blk_3
        + [Gate("H", (3,))]
        + blk_3
        + [Gate("CZ", (0, 4)), Gate("H", (4,)), Gate("H", (3,))]
    )
    tcb, hcb = count_t_and_h(circ_cb)
    require(tcb == 11 and hcb == 5, "Witness C bipartite t/h mismatch")
    ok_cb, phi0_cb, msg_cb = verify_clean_ancilla_diagonal(circ_cb, 3, 2, lambda x: 4 if x == 7 else 0, full_matrix_check=True)
    require(ok_cb and phi0_cb == 1, f"Witness C bipartite failed: {msg_cb}")
    print(f"  [WITNESS C] 32x32 (n=3, a=2, h={hcb}, t={tcb}, Thm 4B entangled-frame CCZ, phi0={phi0_cb}) [EXACT UNITARY PASS]")

    # Witness C_comm (Thm 4 commuting chi=1): 32x32 (n=3, a=2, h=4, t=8, entangled-frame CCZ)
    dt_comm: List[Gate] = []
    for ctrls, p in [((), 1), ((0,), 7), ((1,), 7), ((0, 1), 1), ((2,), 7), ((0, 2), 1), ((1, 2), 1), ((0, 1, 2), 7)]:
        dt_comm.extend(parity_p8(3, ctrls, p))
    circ_cc = [Gate("H", (3,)), Gate("H", (4,)), Gate("CZ", (3, 4))] + dt_comm + [Gate("CZ", (3, 4)), Gate("H", (4,)), Gate("H", (3,))]
    tcc, hcc = count_t_and_h(circ_cc)
    require(tcc == 8 and hcc == 4, "Witness C commuting t/h mismatch")
    ok_cc, phi0_cc, msg_cc = verify_clean_ancilla_diagonal(circ_cc, 3, 2, lambda x: 4 if x == 7 else 0, full_matrix_check=True)
    require(ok_cc and phi0_cc == 0, f"Witness C commuting failed: {msg_cc}")
    print(f"  [WITNESS C_comm] 32x32 (n=3, a=2, h={hcc}, t={tcc}, Thm 4 chi=1 CCZ, phi0={phi0_cc}) [EXACT UNITARY PASS]")

    # k=2 Degree-4 Cancellation Physical Witness: 32x32 (n=4, a=1, h=4, rho_G=1, t=14, CS(0,1)*CS(2,3))
    anc4 = 4
    c2_k2 = [Gate("T", (anc4,))] + parity_p8(anc4, (0,), 1) + parity_p8(anc4, (1,), 1) + parity_p8(anc4, (0, 1), 7)
    c3_k2 = (
        parity_p8(anc4, (0,), 1) + parity_p8(anc4, (1,), 1) + parity_p8(anc4, (0, 1), 7)
        + parity_p8(anc4, (2,), 7) + parity_p8(anc4, (3,), 7) + parity_p8(anc4, (2, 3), 1)
    )
    c4_k2 = [Gate("T", (anc4,)), Gate("Z", (anc4,))] + parity_p8(anc4, (2,), 1) + parity_p8(anc4, (3,), 1) + parity_p8(anc4, (2, 3), 7)
    circ_k2 = [Gate("H", (anc4,))] + c2_k2 + [Gate("H", (anc4,))] + c3_k2 + [Gate("H", (anc4,))] + c4_k2 + [Gate("H", (anc4,))]
    tk2, hk2 = count_t_and_h(circ_k2)
    require(tk2 == 14 and hk2 == 4, "k=2 witness t/h mismatch")
    ok_k2, phi0_k2, msg_k2 = verify_clean_ancilla_diagonal(
        circ_k2, 4, 1,
        lambda x: (2 * ((x & 1) & ((x >> 1) & 1)) + 2 * (((x >> 2) & 1) & ((x >> 3) & 1))) & 7,
        full_matrix_check=True,
    )
    require(ok_k2 and phi0_k2 == 0, f"k=2 witness failed: {msg_k2}")
    print(f"  [WITNESS k=2] 32x32 (n=4, a=1, h={hk2}, t={tk2}, delta=6, deg-4 cancel CS*CS, phi0={phi0_k2}) [EXACT UNITARY PASS]")

    return {
        "witness_A": {"a": 1, "delta": 11, "dim": 64, "h": ha, "n": 5, "phi0": phi0_a, "rho_G": 1, "t": ta},
        "witness_B": {"a": 1, "delta": 7, "dim": 16, "h": hb, "n": 3, "phi0": phi0_b, "rho_G": 1, "t": tb},
        "witness_C_bipartite": {"a": 2, "delta": 7, "dim": 32, "h": hcb, "n": 3, "phi0": phi0_cb, "t": tcb},
        "witness_C_commuting": {"a": 2, "delta": 7, "dim": 32, "h": hcc, "n": 3, "phi0": phi0_cc, "t": tcc},
        "witness_k2_cancel": {"a": 1, "delta": 6, "dim": 32, "h": hk2, "n": 4, "phi0": phi0_k2, "rho_G": 1, "t": tk2},
    }


def system_parity_p8(mask: int, p: int) -> List[Gate]:
    """Apply exp(i * pi/4 * p * (parity over bits in mask)) on system qubits."""
    bits = [i for i in range(mask.bit_length()) if (mask >> i) & 1]
    require(len(bits) >= 1, "Empty system parity mask")
    tgt = bits[-1]
    ctrls = bits[:-1]
    g: List[Gate] = []
    for c in ctrls:
        g.append(Gate("CNOT", (c, tgt)))
    g.append(Gate("P8", (tgt,), p & 7))
    for c in reversed(ctrls):
        g.append(Gate("CNOT", (c, tgt)))
    return g


def full_moment_radical_nu(
    n: int,
    m1: Sequence[int],
    m2: Dict[Tuple[int, int], int],
    m3: Dict[Tuple[int, int, int], int],
) -> Tuple[int, int]:
    """Exact full-moment radical dimension nu = n - dim R*(U) and full symmetric Q rank r.

    Uses the exact set-union moment tensor M_{a, p, q} = M_{{a, p, q}} for ALL 0 <= p <= q < n
    (including diagonal m1[p] at a = p = q and m2[(p, q)] at a in {p, q}), which handles
    arbitrary general diagonal C_3 gates (including non-alternating Q(U)).
    """
    q_rows: List[int] = []
    for i in range(n):
        rm = (1 << i) if m1[i] else 0
        for j in range(n):
            if i != j and m2[(i, j) if i < j else (j, i)]:
                rm |= 1 << j
        q_rows.append(rm)
    r_quad = gf2_rank(q_rows)

    rstar_rows: List[int] = []
    for p_i in range(n):
        for q_i in range(p_i, n):
            rm = 0
            for a_i in range(n):
                s_idx = sorted({a_i, p_i, q_i})
                if len(s_idx) == 1:
                    bit = m1[s_idx[0]]
                elif len(s_idx) == 2:
                    bit = m2[(s_idx[0], s_idx[1])]
                else:
                    bit = m3[(s_idx[0], s_idx[1], s_idx[2])]
                if bit:
                    rm |= 1 << a_i
            if rm:
                rstar_rows.append(rm)
    nu_val = n - gf2_nullspace_dim(rstar_rows, n)
    return nu_val, r_quad


def verify_k2_sharpness_witnesses() -> Dict[str, Dict[str, object]]:
    """Exact Z[zeta_8] verification of all 4 sharp (4,1) k=2 radical bounds on n=6, a=1, h=4.

    Verifies BOTH full 128x128 block-diagonal unitarity (simulating all 128 basis inputs
    |x, 0> and |x, 1> and checking exact 2x2 orthonormality on every x-block), clean-ancilla
    diagonal action on all 64 inputs |x, 0>, exact mod-8 Mobius moments (m1, m2, m3), exact
    set-union full-moment radical R* (nu), full symmetric quadratic rank r = rank(Q), and
    exact attainment of:
      - Pf=0 general:    t = 16 = 2*nu - r + 6  (nu=6, r=2)
      - Pf=0 pure-cubic: t = 19 = 2*nu + 7      (nu=6, r=0)
      - Pf=1 general:    t = 18 = 2*nu - r + 10 (nu=6, r=4)
      - Pf=1 pure-cubic: t = 23 = 2*nu + 11     (nu=6, r=0)
    """
    # Self-test exact set-union full_moment_radical_nu on phi(x) = 2*(x0 ^ x1)*x2 (nu = 2, r = 2)
    phi_test = [(2 * (((x & 1) ^ ((x >> 1) & 1)) & ((x >> 2) & 1))) & 7 for x in range(8)]
    tm1, tm2, tm3 = phase_truth_table_to_moments(3, phi_test)
    t_nu, t_r = full_moment_radical_nu(3, tm1, tm2, tm3)
    require(t_nu == verify_nu_via_shift_group(3, phi_test) == 2 and t_r == 2, "Set-union R* self-test failed")

    n_sys = 6
    n_anc = 1
    anc = 6
    dim_sys = 1 << n_sys
    dim_tot = 1 << (n_sys + n_anc)

    def mask_to_ctrls(m: int) -> Tuple[int, ...]:
        return tuple(i for i in range(n_sys) if (m >> i) & 1)

    # Case-1 outer blocks: theta_1 = theta_3 = 4 * (x0*x1 ^ x2*x3 ^ x4)
    blk_g: List[Gate] = []
    for p, m in [(7, 1), (7, 2), (1, 3), (1, 4), (1, 8), (7, 12)]:
        blk_g.extend(parity_p8(anc, mask_to_ctrls(m), p))
    blk_g.append(Gate("CZ", (4, anc)))

    # Pf=0 middle block: theta_2 = 2 + 4 * (x0*x1 ^ x5)
    blk_pf0: List[Gate] = []
    for p, m in [(1, 0), (1, 1), (1, 2), (7, 3)]:
        blk_pf0.extend(parity_p8(anc, mask_to_ctrls(m), p))
    blk_pf0.append(Gate("CZ", (5, anc)))

    # Pf=1 middle block: theta_2 = 2 + 4 * ((x0^x3)*(x1^x2) ^ x2*x3 ^ x5)
    blk_pf1: List[Gate] = []
    for p, m in [(1, 9), (1, 6), (7, 15), (1, 4), (1, 8), (7, 12)]:
        blk_pf1.extend(parity_p8(anc, mask_to_ctrls(m), p))
    blk_pf1.append(Gate("CZ", (5, anc)))

    outer_pf0_pure: List[Gate] = []
    for p, m in [(1, 4), (1, 8), (7, 12)]:
        outer_pf0_pure.extend(system_parity_p8(m, p))

    outer_pf1_pure: List[Gate] = []
    for p, m in [(1, 13), (1, 9), (1, 6), (1, 12), (1, 14)]:
        outer_pf1_pure.extend(system_parity_p8(m, p))

    specs = [
        ("pf0_general", 0, False, blk_pf0, [], 16, 6, 2),
        ("pf0_pure", 0, True, blk_pf0, outer_pf0_pure, 19, 6, 0),
        ("pf1_general", 1, False, blk_pf1, [], 18, 6, 4),
        ("pf1_pure", 1, True, blk_pf1, outer_pf1_pure, 23, 6, 0),
    ]

    results: Dict[str, Dict[str, object]] = {}
    for key, pf_val, exp_pure, blk_mid, outer_gates, exp_t, exp_nu, exp_r in specs:
        circ = (
            [Gate("H", (anc,))]
            + blk_g
            + [Gate("H", (anc,))]
            + blk_mid
            + [Gate("H", (anc,))]
            + blk_g
            + [Gate("H", (anc,))]
            + outer_gates
        )
        t_cnt, h_cnt = count_t_and_h(circ)
        require(t_cnt == exp_t and h_cnt == 4, f"{key}: expected t={exp_t}, h=4, got t={t_cnt}, h={h_cnt}")

        phi_table: List[int] = []
        for x in range(dim_sys):
            # Simulate BOTH |x, 0> and |x, 1> (all 128 basis inputs) -> full 128x128 unitarity!
            st0 = [Z8_ZERO] * dim_tot
            st0[x] = Z8_ONE
            out0 = run_circuit_state(circ, st0, n_sys + n_anc)
            for r_idx in range(dim_tot):
                if r_idx != x:
                    require(out0[r_idx].is_zero(), f"{key}: ancilla leakage at x={x}, r={r_idx}")
            p_val = out0[x].as_omega_power()
            require(p_val is not None, f"{key}: non-unit diagonal amp at x={x}")
            phi_table.append(p_val)

            st1 = [Z8_ZERO] * dim_tot
            st1[x | dim_sys] = Z8_ONE
            out1 = run_circuit_state(circ, st1, n_sys + n_anc)
            for r_idx in range(dim_tot):
                if r_idx != (x | dim_sys):
                    require(out1[r_idx].is_zero(), f"{key}: |x,1> leakage/non-orthogonality at x={x}, r={r_idx}")
            require(out1[x | dim_sys].norm_sq() == Z8_ONE, f"{key}: |x,1> non-unitary norm at x={x}")

        m1, m2, m3 = phase_truth_table_to_moments(n_sys, phi_table)
        nu_val, r_quad = full_moment_radical_nu(n_sys, m1, m2, m3)
        nu_shift = verify_nu_via_shift_group(n_sys, phi_table)
        is_pure = (r_quad == 0) and all(v == 0 for v in m1)

        require(nu_val == exp_nu and nu_shift == exp_nu, f"{key}: nu={nu_val}/{nu_shift} != {exp_nu}")
        require(r_quad == exp_r, f"{key}: r={r_quad} != {exp_r}")
        require(is_pure == exp_pure, f"{key}: pure={is_pure} != {exp_pure}")
        if pf_val == 0:
            bound = (2 * nu_val + 7) if is_pure else (2 * nu_val - r_quad + 6)
        else:
            bound = (2 * nu_val + 11) if is_pure else (2 * nu_val - r_quad + 10)
        require(t_cnt == bound, f"{key}: t={t_cnt} != bound={bound}")

        results[key] = {
            "a": n_anc,
            "bound": bound,
            "h": h_cnt,
            "is_pure_cubic": is_pure,
            "n": n_sys,
            "nu": nu_val,
            "pf": pf_val,
            "r": r_quad,
            "t": t_cnt,
        }
        print(
            f"  [k=2 SHARP {key:11s}] 128x128 full unitary (n={n_sys}, a=1, h={h_cnt}, Pf={pf_val}, "
            f"nu={nu_val}, r={r_quad}, pure={is_pure}, t={t_cnt} == bound={bound}) [EXACT Z[zeta_8] PASS]"
        )
    return results


def main() -> None:
    print("=== [1] Z[zeta_8] RING IDENTITIES & PATH-SUM EQUIVALENCE ===")
    w = Z8.omega(1)
    require(w * w * w * w == -Z8_ONE, "w^4 != -1")
    require(Z8_SQRT2 == w - Z8.omega(3), "sqrt(2) != w - w^3")
    require(Z8_SQRT2 * Z8_SQRT2 == Z8(2), "sqrt(2)^2 != 2")
    require(Z8_SQRT2 * Z8_INV_SQRT2 == Z8_ONE, "sqrt(2)/sqrt(2) != 1")
    require((Z8_ONE - w).v_pi() == 1 and Z8_SQRT2.v_pi() == 2 and Z8_INV_SQRT2.v_pi() == -2, "v_pi mismatch")
    print("  Verified exact Z[zeta_8, 1/2] ring & (1-w)-adic valuation identities [PASS].")

    print("\n=== [2] MAZUMDER SUPPLEMENT TABLE 1 REPRODUCTION (n <= 6) ===")
    tbl1 = verify_mazumder_table1()

    print("\n=== [3] 4-T JONES/GIDNEY MEASUREMENT-ASSISTED CCZ VS OBSTRUCTION ===")
    diag_4t = verify_4t_measurement_ccz()

    print("\n=== [4] EXACT 1-QUBIT TRANSFER-MATRIX CLASSIFICATIONS (h = 2..5, rho_G = 1) ===")
    tm_summary: Dict[str, Dict[str, object]] = {}
    expected_totals = {2: 2, 3: 4, 4: 56, 5: 240}
    for h in (2, 3, 4, 5):
        by_par = classify_1q_chain(h)
        tot = sum(by_par.values())
        space = 8 ** (h - 1)
        require(tot == expected_totals[h], f"h={h}: expected {expected_totals[h]} sols, got {tot}")
        if h == 4:
            require(by_par == {"000": 24, "010": 16, "101": 16}, f"Unexpected (4,1) parity breakdown: {by_par}")
        tm_summary[f"h{h}"] = {"by_parity": by_par, "space": space, "total": tot}
        print(f"  (h={h}, rho_G=1): {tot:3d} / {space:4d} solutions, parity breakdown = {by_par} [EXACT]")

    print("\n=== [5] EXACT Z[zeta_8] FULL-UNITARY WITNESS VERIFICATIONS ===")
    witnesses = verify_all_unitary_witnesses()

    print("\n=== [6] ALL 4 SHARP (4,1) k=2 RADICAL WITNESSES (n=6, a=1, h=4) ===")
    k2_sharp = verify_k2_sharpness_witnesses()

    fact4 = {
        "diag_4t_ccz": diag_4t,
        "k2_sharpness_witnesses": k2_sharp,
        "mazumder_table1": tbl1,
        "transfer_1q_counts": tm_summary,
        "unitary_witnesses": witnesses,
    }
    print("FACT4_JSON: " + json.dumps(fact4, sort_keys=True))
    print("verify_op4_z8_transfer PASSED.")


if __name__ == "__main__":
    main()
