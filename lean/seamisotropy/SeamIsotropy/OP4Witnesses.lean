/-
  SeamIsotropy.OP4Witnesses — Exact Z[zeta_8] kernel-verified clean-input action
  certificates for all sharp OP4 bounds and structural phenomena:
    * Witness B (n = 3, a = 1, h = 3, t = 11 = 2*nu + 5): Sharp CCZ witness for
      Theorem 5.3 at (h, rho_G) = (3, 1), k = 1;
    * Witness A (n = 5, a = 1, h = 4, t = 12 = 2*nu + 2): Sharp rank-4 double-CCZ
      witness for Theorem 6.3 at (h, rho_G) = (4, 1), k = 2;
    * Witness C (n = 3, a = 2, h = 5, t = 11): Entangled-frame ordered 2-layer
      rank-1 bipartite witness (r_0 = 2, r_mid = 1, r_2 = 2) implementing CCZ;
    * Witness D (n = 4, a = 1, h = 4, t = 14): Physical (4, 1) Case 2 k = 2
      degree-4 cancellation witness implementing CS(0,1) * CS(2,3);
    * Sharpness Witnesses E, F, G, H (n = 6, a = 1, h = 4, nu = 6): Kernel-verified
      clean-input Z[zeta_8] action, C_3 Mobius certification, trivial full-moment
      radical (nu = 6), and exact quadratic rank r attaining ALL FOUR (4, 1) k = 2
      radical bounds:
        - Witness E (Pf=0 general):    t = 16 = 2*nu - r + 6  (nu = 6, r = 2)
        - Witness F (Pf=0 pure-cubic): t = 19 = 2*nu + 7      (nu = 6, r = 0)
        - Witness G (Pf=1 general):    t = 18 = 2*nu - r + 10 (nu = 6, r = 4)
        - Witness H (Pf=1 pure-cubic): t = 23 = 2*nu + 11     (nu = 6, r = 0).

  All eight circuits are verified across 100% of computational basis clean inputs
  |x, 0^a> by exact unscaled Z[zeta_8] statevector simulation in Lean's kernel
  (`decide`, exact integer arithmetic, constructive proofs strictly within
  [propext, Quot.sound]).
-/
import SeamIsotropy.Z8Ring
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian

namespace SeamIsotropy
namespace OP4Witnesses

/-! ### 1. Exact Gate-Level Ancilla-Register Z[zeta_8] Simulator -/

/-- Exact system-diagonal Clifford+T gate set on (n system qubits, a ancilla qubits).
    `parityP8 sysMask ancMask k` represents the CNOT-conjugated phase gate
    exp(i pi k / 4 * (<sysMask, x> XOR <ancMask, y>)), contributing 1 T-gate iff k is odd.
    `czSysAnc s a` represents CZ(sys s, anc a) (0 T-gates, 0 H-gates).
    `hAnc a` represents the unscaled Hadamard sqrt(2) * H on ancilla a (0 T-gates, 1 H-gate). -/
inductive AncGate where
  | hAnc     (anc : Nat)
  | parityP8 (sysMask : Nat) (ancMask : Nat) (k : Fin 8)
  | czSysAnc (sys : Nat) (anc : Nat)
  deriving DecidableEq, Repr

def gateTCount : AncGate → Nat
  | .hAnc _         => 0
  | .parityP8 _ _ k => k.1 % 2
  | .czSysAnc _ _   => 0

def gateHCount : AncGate → Nat
  | .hAnc _         => 1
  | .parityP8 _ _ _ => 0
  | .czSysAnc _ _   => 0

def tCount : List AncGate → Nat
  | []      => 0
  | g :: gs => gateTCount g + tCount gs

def hCount : List AncGate → Nat
  | []      => 0
  | g :: gs => gateHCount g + hCount gs

/-- Bit extraction `(x >> i) & 1 == 1`. -/
def testBit (x i : Nat) : Bool :=
  ((x >>> i) &&& 1) == 1

/-- Parity mod 2 of `(mask &&& x)` over the lowest 6 bits (covers all n <= 6 witnesses). -/
def maskParity6 (mask x : Nat) : Bool :=
  let m := mask &&& x
  xor (testBit m 0)
    (xor (testBit m 1)
      (xor (testBit m 2)
        (xor (testBit m 3)
          (xor (testBit m 4) (testBit m 5)))))

/-- Apply one gate to a 1-ancilla unscaled Z[zeta_8] statevector `(v0, v1)` at fixed system x. -/
def stepGate1Anc (x : Nat) (g : AncGate) (v : Z8 × Z8) : Z8 × Z8 :=
  match g with
  | .hAnc _ => Z8.stepH v
  | .parityP8 sm am k =>
      let px := maskParity6 sm x
      let a0 := testBit am 0
      let p0 := px
      let p1 := xor px a0
      (if p0 then Z8.mulOmega k v.1 else v.1,
       if p1 then Z8.mulOmega k v.2 else v.2)
  | .czSysAnc s _ =>
      if testBit x s then (v.1, Z8.neg v.2) else v

/-- Execute a 1-ancilla circuit on input |x, 0>. -/
def evalCircuit1Anc (circ : List AncGate) (x : Nat) : Z8 × Z8 :=
  circ.foldl (fun st g => stepGate1Anc x g st) (Z8.one, Z8.zero)

/-- 2-ancilla unscaled Z[zeta_8] statevector `(v00, v10, v01, v11)` where bit 0 is anc 0
    and bit 1 is anc 1. -/
abbrev State2Anc := Z8 × Z8 × Z8 × Z8

def stepGate2Anc (x : Nat) (g : AncGate) (v : State2Anc) : State2Anc :=
  let (v00, v10, v01, v11) := v
  match g with
  | .hAnc a =>
      if a == 0 then
        (Z8.add v00 v10, Z8.sub v00 v10, Z8.add v01 v11, Z8.sub v01 v11)
      else
        (Z8.add v00 v01, Z8.add v10 v11, Z8.sub v00 v01, Z8.sub v10 v11)
  | .parityP8 sm am k =>
      let px := maskParity6 sm x
      let a0 := testBit am 0
      let a1 := testBit am 1
      let ph := fun (b0 b1 : Bool) (z : Z8) =>
        if xor px (xor (a0 && b0) (a1 && b1)) then Z8.mulOmega k z else z
      (ph false false v00, ph true false v10, ph false true v01, ph true true v11)
  | .czSysAnc s a =>
      if testBit x s then
        if a == 0 then (v00, Z8.neg v10, v01, Z8.neg v11)
        else (v00, v10, Z8.neg v01, Z8.neg v11)
      else v

/-- Execute a 2-ancilla circuit on input |x, 0, 0>. -/
def evalCircuit2Anc (circ : List AncGate) (x : Nat) : State2Anc :=
  circ.foldl (fun st g => stepGate2Anc x g st) (Z8.one, Z8.zero, Z8.zero, Z8.zero)

/-! ### 2. Witness B: Sharp (h = 3, rho_G = 1, k = 1) CCZ Circuit (n = 3, t = 11 = 2*nu + 5) -/

def c1_ccz : List AncGate :=
  [ .parityP8 1 0 7,  -- Tdg(x0)
    .parityP8 2 0 7,  -- Tdg(x1)
    .parityP8 3 0 1,  -- T(x0 ^ x1)
    .parityP8 4 0 2 ] -- S(x2)

def blk_ccz : List AncGate :=
  [ .parityP8 0 1 1,  -- T(anc)
    .parityP8 1 1 1,  -- T(x0 ^ anc)
    .parityP8 2 1 1,  -- T(x1 ^ anc)
    .parityP8 3 1 7,  -- Tdg(x0 ^ x1 ^ anc)
    .czSysAnc 2 0 ]   -- CZ(x2, anc)

def witnessB_circuit : List AncGate :=
  c1_ccz ++ [.hAnc 0] ++ blk_ccz ++ [.hAnc 0] ++ blk_ccz ++ [.hAnc 0]

def cczPhase (x : Fin 8) : Fin 8 :=
  if x.1 == 7 then 4 else 0

theorem witnessB_counts :
    tCount witnessB_circuit = 11 ∧ hCount witnessB_circuit = 3 := by
  exact ⟨rfl, rfl⟩

/-- Exact 16-amplitude Z[zeta_8] verification of Witness B across all 8 inputs |x, 0>:
    implementing CCZ with global phase omega^1, clean ancilla |0>, and t = 11 = 2*nu + 5. -/
theorem witnessB_exact_unitary :
    ∀ x : Fin 8,
      evalCircuit1Anc witnessB_circuit x.1 =
        (Z8.mul (Z8.scaleInt 2 Z8.sqrt2) (Z8.omegaPow (1 + cczPhase x)), Z8.zero) := by
  decide

/-! ### 3. Witness A: Sharp (h = 4, rho_G = 1, k = 2) Rank-4 Double-CCZ (n = 5, t = 12 = 2*nu + 2) -/

def witnessA_c2 : List AncGate :=
  [ .parityP8 1  1 1,  -- T(x0 ^ anc)
    .parityP8 2  1 1,  -- T(x1 ^ anc)
    .parityP8 3  1 7,  -- Tdg(x0 ^ x1 ^ anc)
    .parityP8 4  1 7,  -- Tdg(x2 ^ anc)
    .parityP8 8  1 7,  -- Tdg(x3 ^ anc)
    .parityP8 12 1 1 ] -- T(x2 ^ x3 ^ anc)

def witnessA_c4 : List AncGate :=
  [ .parityP8 1  1 7,  -- Tdg(x0 ^ anc)
    .parityP8 2  1 7,  -- Tdg(x1 ^ anc)
    .parityP8 3  1 1,  -- T(x0 ^ x1 ^ anc)
    .parityP8 4  1 1,  -- T(x2 ^ anc)
    .parityP8 8  1 1,  -- T(x3 ^ anc)
    .parityP8 12 1 7 ] -- Tdg(x2 ^ x3 ^ anc)

def witnessA_circuit : List AncGate :=
  [.hAnc 0] ++ witnessA_c2 ++ [.hAnc 0, .czSysAnc 4 0, .hAnc 0] ++ witnessA_c4 ++ [.hAnc 0]

def doubleCCZPhase (x : Fin 32) : Fin 8 :=
  let x0 := testBit x.1 0
  let x1 := testBit x.1 1
  let x2 := testBit x.1 2
  let x3 := testBit x.1 3
  let x4 := testBit x.1 4
  if xor (x0 && x1) (x2 && x3) && x4 then 4 else 0

theorem witnessA_counts :
    tCount witnessA_circuit = 12 ∧ hCount witnessA_circuit = 4 := by
  exact ⟨rfl, rfl⟩

/-- Exact 64-amplitude Z[zeta_8] verification of Witness A across all 32 inputs |x, 0>:
    implementing diag((-1)^{(x0*x1 XOR x2*x3) * x4}) with global phase 1, clean ancilla |0>,
    and t = 12 = 2*nu + 2 (attaining the sharp rank-2k (4, 1) bound!). -/
theorem witnessA_exact_unitary :
    ∀ x : Fin 32,
      evalCircuit1Anc witnessA_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (doubleCCZPhase x)), Z8.zero) := by
  decide

/-! ### 4. Witness C: Entangled-Frame Theorem 4B Witness (n = 3, a = 2, h = 5, t = 11) -/

def witnessC_circuit : List AncGate :=
  [.hAnc 0, .hAnc 1, .czSysAnc 0 1]
  ++ c1_ccz ++ blk_ccz
  ++ [.hAnc 0]
  ++ blk_ccz
  ++ [.czSysAnc 0 1, .hAnc 1, .hAnc 0]

theorem witnessC_counts :
    tCount witnessC_circuit = 11 ∧ hCount witnessC_circuit = 5 := by
  exact ⟨rfl, rfl⟩

/-- Exact 32-amplitude Z[zeta_8] verification of Witness C across all 8 inputs |x, 0, 0>:
    entangled outer Cliffords (r_0 = 2, r_mid = 1, r_2 = 2, h = 5, a = 2) implementing CCZ
    with clean restoration of BOTH ancillas |0, 0> and t = 11 >= delta(CCZ) = 7. -/
theorem witnessC_exact_unitary :
    ∀ x : Fin 8,
      evalCircuit2Anc witnessC_circuit x.1 =
        (Z8.mul (Z8.scaleInt 4 Z8.sqrt2) (Z8.omegaPow (1 + cczPhase x)),
         Z8.zero, Z8.zero, Z8.zero) := by
  decide

/-! ### 5. Witness D: Physical (4, 1) Case 2 k = 2 Degree-4 Cancellation (n = 4, a = 1, h = 4, t = 14) -/

def witnessD_c2 : List AncGate :=
  [ .parityP8 0 1 1,  -- T(anc)
    .parityP8 1 1 1,  -- T(x0 ^ anc)
    .parityP8 2 1 1,  -- T(x1 ^ anc)
    .parityP8 3 1 7 ] -- Tdg(x0 ^ x1 ^ anc)

def witnessD_c3 : List AncGate :=
  [ .parityP8 1  1 1,  -- T(x0 ^ anc)
    .parityP8 2  1 1,  -- T(x1 ^ anc)
    .parityP8 3  1 7,  -- Tdg(x0 ^ x1 ^ anc)
    .parityP8 4  1 7,  -- Tdg(x2 ^ anc)
    .parityP8 8  1 7,  -- Tdg(x3 ^ anc)
    .parityP8 12 1 1 ] -- T(x2 ^ x3 ^ anc)

def witnessD_c4 : List AncGate :=
  [ .parityP8 0  1 1,  -- T(anc)
    .parityP8 0  1 4,  -- Z(anc)
    .parityP8 4  1 1,  -- T(x2 ^ anc)
    .parityP8 8  1 1,  -- T(x3 ^ anc)
    .parityP8 12 1 7 ] -- Tdg(x2 ^ x3 ^ anc)

def witnessD_circuit : List AncGate :=
  [.hAnc 0] ++ witnessD_c2 ++ [.hAnc 0] ++ witnessD_c3 ++ [.hAnc 0] ++ witnessD_c4 ++ [.hAnc 0]

def csCsPhase (x : Fin 16) : Fin 8 :=
  let p01 : Fin 8 := if testBit x.1 0 && testBit x.1 1 then 2 else 0
  let p23 : Fin 8 := if testBit x.1 2 && testBit x.1 3 then 2 else 0
  p01 + p23

theorem witnessD_counts :
    tCount witnessD_circuit = 14 ∧ hCount witnessD_circuit = 4 := by
  exact ⟨rfl, rfl⟩

/-- Exact 32-amplitude Z[zeta_8] verification of Witness D across all 16 inputs |x, 0>:
    physical realization of the k = 2 degree-4 cancellation identity
    2(x0x1 XOR x2x3) + 4(x0x1)(x0x1 XOR x2x3) = 6 x0x1 + 2 x2x3 (mod 8),
    implementing CS(0,1) * CS(2,3) with clean ancilla |0> and t = 14 >> delta = 6. -/
theorem witnessD_exact_unitary :
    ∀ x : Fin 16,
      evalCircuit1Anc witnessD_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (csCsPhase x)), Z8.zero) := by
  decide

/-! ### 6. Exact 6-Qubit C_3 Mobius, Full-Moment Radical, and Quadratic Rank Evaluator -/

def popcount6 (x : Nat) : Nat :=
  (if testBit x 0 then 1 else 0) +
  (if testBit x 1 then 1 else 0) +
  (if testBit x 2 then 1 else 0) +
  (if testBit x 3 then 1 else 0) +
  (if testBit x 4 then 1 else 0) +
  (if testBit x 5 then 1 else 0)

def mobiusPass6 (step : Nat) (xs : List (Fin 8)) : List (Fin 8) :=
  (List.range 64).map fun idx =>
    let cur := xs.getD idx 0
    if (idx &&& step) == 0 then cur else cur - xs.getD (idx ^^^ step) 0

def mobius6 (phi : Fin 64 → Fin 8) : List (Fin 8) :=
  let init : List (Fin 8) := (List.finRange 64).map phi
  mobiusPass6 32 (mobiusPass6 16 (mobiusPass6 8 (mobiusPass6 4 (mobiusPass6 2 (mobiusPass6 1 init)))))

/-- Exact diagonal C_3 membership on 6 qubits: for |A| >= 4 coeff = 0;
    for |A| = 2 coeff is even; for |A| = 3 coeff is divisible by 4. -/
def isC3Mobius6 (m : List (Fin 8)) : Bool :=
  (List.range 64).all fun mask =>
    let wt := popcount6 mask
    let c := (m.getD mask 0).1
    if wt >= 4 then c == 0
    else if wt == 2 then c % 2 == 0
    else if wt == 3 then c % 4 == 0
    else true

/-- Quadratic moment matrix Q(U) (6 x 6 over F_2) extracted from Mobius table m. -/
def quadMat6 (m : List (Fin 8)) : Mat 6 6 :=
  fun i j =>
    if i.1 == j.1 then
      ((m.getD (1 <<< i.1) 0).1 % 2) == 1
    else
      (((m.getD ((1 <<< i.1) ||| (1 <<< j.1)) 0).1 / 2) % 2) == 1

/-- Full third-moment entry Mfull_{a, p, q} = (m[mask] / 2^{wt-1}) mod 2 (retaining diagonals). -/
def fullMomentBit6 (m : List (Fin 8)) (a p q : Nat) : Bool :=
  let mask := (1 <<< a) ||| (1 <<< p) ||| (1 <<< q)
  let wt := popcount6 mask
  let c := (m.getD mask 0).1
  if wt == 1 then (c % 2) == 1
  else if wt == 2 then ((c / 2) % 2) == 1
  else ((c / 4) % 2) == 1

/-- Check whether the full-moment radical R*(U) is trivial ({0}), proving exact nu(U) = 6. -/
def fullMomentRadTrivial6 (m : List (Fin 8)) : Bool :=
  (List.range 64).all fun w =>
    if w == 0 then true
    else
      (List.range 6).any fun p =>
        (List.range 6).any fun q =>
          if q < p then false
          else
            let s := (List.range 6).foldl (fun acc a =>
              if testBit w a then xor acc (fullMomentBit6 m a p q) else acc) false
            s

/-! ### 7. Sharpness Witnesses E, F, G, H for All Four (4, 1) k = 2 Radical Bounds (n = 6) -/

def s43_block_g : List AncGate :=
  [ .parityP8 1  1 7,  -- Tdg(x0 ^ anc)
    .parityP8 2  1 7,  -- Tdg(x1 ^ anc)
    .parityP8 3  1 1,  -- T(x0 ^ x1 ^ anc)
    .parityP8 4  1 1,  -- T(x2 ^ anc)
    .parityP8 8  1 1,  -- T(x3 ^ anc)
    .parityP8 12 1 7,  -- Tdg(x2 ^ x3 ^ anc)
    .czSysAnc 4 0 ]    -- CZ(x4, anc)

def s43_block_c_pf0 : List AncGate :=
  [ .parityP8 0 1 1,   -- T(anc)
    .parityP8 1 1 1,   -- T(x0 ^ anc)
    .parityP8 2 1 1,   -- T(x1 ^ anc)
    .parityP8 3 1 7,   -- Tdg(x0 ^ x1 ^ anc)
    .czSysAnc 5 0 ]    -- CZ(x5, anc)

def s43_block_c_pf1 : List AncGate :=
  [ .parityP8 9  1 1,  -- T(x0 ^ x3 ^ anc)
    .parityP8 6  1 1,  -- T(x1 ^ x2 ^ anc)
    .parityP8 15 1 7,  -- Tdg(x0 ^ x1 ^ x2 ^ x3 ^ anc)
    .parityP8 4  1 1,  -- T(x2 ^ anc)
    .parityP8 8  1 1,  -- T(x3 ^ anc)
    .parityP8 12 1 7,  -- Tdg(x2 ^ x3 ^ anc)
    .czSysAnc 5 0 ]    -- CZ(x5, anc)

def s43_out_pf0 : List AncGate :=
  [ .parityP8 4  0 1,
    .parityP8 8  0 1,
    .parityP8 12 0 7 ]

def s43_out_pf1 : List AncGate :=
  [ .parityP8 13 0 1,
    .parityP8 9  0 1,
    .parityP8 6  0 1,
    .parityP8 12 0 1,
    .parityP8 14 0 1 ]

def witnessE_pf0_gen_circuit : List AncGate :=
  [.hAnc 0] ++ s43_block_g ++ [.hAnc 0] ++ s43_block_c_pf0 ++ [.hAnc 0] ++ s43_block_g ++ [.hAnc 0]

def witnessF_pf0_pure_circuit : List AncGate :=
  s43_out_pf0 ++ witnessE_pf0_gen_circuit

def witnessG_pf1_gen_circuit : List AncGate :=
  [.hAnc 0] ++ s43_block_g ++ [.hAnc 0] ++ s43_block_c_pf1 ++ [.hAnc 0] ++ s43_block_g ++ [.hAnc 0]

def witnessH_pf1_pure_circuit : List AncGate :=
  s43_out_pf1 ++ witnessG_pf1_gen_circuit

/-- Closed-form phase oracle for a signed parity block at anc = 0. -/
def evalSignedPhase6 (terms : List (Fin 8 × Nat)) (x : Nat) : Fin 8 :=
  terms.foldl (fun acc t => if maskParity6 t.2 x then acc + t.1 else acc) 0

def witnessE_phase (x : Fin 64) : Fin 8 :=
  let x0 := testBit x.1 0; let x1 := testBit x.1 1
  let x2 := testBit x.1 2; let x3 := testBit x.1 3
  let x4 := testBit x.1 4; let x5 := testBit x.1 5
  let g := xor (xor (x0 && x1) (x2 && x3)) x4
  let c := xor (x0 && x1) x5
  let p0g := evalSignedPhase6 [(7, 1), (7, 2), (1, 3), (1, 4), (1, 8), (7, 12)] x.1
  let p0c := evalSignedPhase6 [(1, 0), (1, 1), (1, 2), (7, 3)] x.1
  let gam : Fin 8 := (if g then 2 else 0) + (if c && g then 4 else 0)
  p0g + p0c + p0g + gam

def witnessF_phase (x : Fin 64) : Fin 8 :=
  witnessE_phase x + evalSignedPhase6 [(1, 4), (1, 8), (7, 12)] x.1

def witnessG_phase (x : Fin 64) : Fin 8 :=
  let x0 := testBit x.1 0; let x1 := testBit x.1 1
  let x2 := testBit x.1 2; let x3 := testBit x.1 3
  let x4 := testBit x.1 4; let x5 := testBit x.1 5
  let g := xor (xor (x0 && x1) (x2 && x3)) x4
  let c := xor (xor (x0 && xor x1 x2) (x1 && x3)) x5
  let p0g := evalSignedPhase6 [(7, 1), (7, 2), (1, 3), (1, 4), (1, 8), (7, 12)] x.1
  let p0c := evalSignedPhase6 [(1, 9), (1, 6), (7, 15), (1, 4), (1, 8), (7, 12)] x.1
  let gam : Fin 8 := (if g then 2 else 0) + (if c && g then 4 else 0)
  p0g + p0c + p0g + gam

def witnessH_phase (x : Fin 64) : Fin 8 :=
  witnessG_phase x + evalSignedPhase6 [(1, 13), (1, 9), (1, 6), (1, 12), (1, 14)] x.1

theorem witnessE_pf0_gen_counts :
    tCount witnessE_pf0_gen_circuit = 16 ∧ hCount witnessE_pf0_gen_circuit = 4 :=
  ⟨rfl, rfl⟩

theorem witnessF_pf0_pure_counts :
    tCount witnessF_pf0_pure_circuit = 19 ∧ hCount witnessF_pf0_pure_circuit = 4 :=
  ⟨rfl, rfl⟩

theorem witnessG_pf1_gen_counts :
    tCount witnessG_pf1_gen_circuit = 18 ∧ hCount witnessG_pf1_gen_circuit = 4 :=
  ⟨rfl, rfl⟩

theorem witnessH_pf1_pure_counts :
    tCount witnessH_pf1_pure_circuit = 23 ∧ hCount witnessH_pf1_pure_circuit = 4 :=
  ⟨rfl, rfl⟩

/-- Sharpness Witness E (Pf=0 general, n=6, t=16 = 2*nu - r + 6, nu=6, r=2):
    exact clean-input Z[zeta_8] action across all 64 inputs |x, 0>. -/
theorem witnessE_pf0_gen_clean_action :
    ∀ x : Fin 64,
      evalCircuit1Anc witnessE_pf0_gen_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (witnessE_phase x)), Z8.zero) := by
  decide

/-- Sharpness Witness F (Pf=0 pure-cubic, n=6, t=19 = 2*nu + 7, nu=6, r=0):
    exact clean-input Z[zeta_8] action across all 64 inputs |x, 0>. -/
theorem witnessF_pf0_pure_clean_action :
    ∀ x : Fin 64,
      evalCircuit1Anc witnessF_pf0_pure_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (witnessF_phase x)), Z8.zero) := by
  decide

/-- Sharpness Witness G (Pf=1 general, n=6, t=18 = 2*nu - r + 10, nu=6, r=4):
    exact clean-input Z[zeta_8] action across all 64 inputs |x, 0>. -/
theorem witnessG_pf1_gen_clean_action :
    ∀ x : Fin 64,
      evalCircuit1Anc witnessG_pf1_gen_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (witnessG_phase x)), Z8.zero) := by
  decide

/-- Sharpness Witness H (Pf=1 pure-cubic, n=6, t=23 = 2*nu + 11, nu=6, r=0):
    exact clean-input Z[zeta_8] action across all 64 inputs |x, 0>. -/
theorem witnessH_pf1_pure_clean_action :
    ∀ x : Fin 64,
      evalCircuit1Anc witnessH_pf1_pure_circuit x.1 =
        (Z8.mul (Z8.ofInt 4) (Z8.omegaPow (witnessH_phase x)), Z8.zero) := by
  decide

/-- Kernel C_3 membership, trivial full-moment radical (nu = 6), and exact quadratic
    rank r in {2, 0, 4, 0} for all four S4.3 sharpness witnesses E, F, G, H! -/
theorem witnessEFGH_c3_nu6_ranks :
    let mE := mobius6 witnessE_phase
    let mF := mobius6 witnessF_phase
    let mG := mobius6 witnessG_phase
    let mH := mobius6 witnessH_phase
    (isC3Mobius6 mE = true ∧ fullMomentRadTrivial6 mE = true ∧ matRank (quadMat6 mE) = 2) ∧
    (isC3Mobius6 mF = true ∧ fullMomentRadTrivial6 mF = true ∧ matRank (quadMat6 mF) = 0) ∧
    (isC3Mobius6 mG = true ∧ fullMomentRadTrivial6 mG = true ∧ matRank (quadMat6 mG) = 4) ∧
    (isC3Mobius6 mH = true ∧ fullMomentRadTrivial6 mH = true ∧ matRank (quadMat6 mH) = 0) := by
  decide

end OP4Witnesses
end SeamIsotropy
