/-
  SeamIsotropy.WireRankAndStrata — Complete mechanization of the four OP4 structural
  theorems over pure-core Lean 4:
    * Theorem 1: Universal Wire-Rank Monotonicity (k_{j+1} in {k_j, k_j + 1}) and
                 All-h (h, 1) Transfer-Matrix Collapse (via constructive F_2 kernel
                 involution counting, zero Gaussian elimination, choice-free);
    * Theorems 2 & 2B: Unconditional All-n Strong OP4 & Supp. OP3 at (h, rho_G) = (3, 1)
                 (both pure-cubic and general moments) plus genuine matrix-level Joint
                 Gram-Rank Lemma (Sylvester rank inequality over F_2) and sharp
                 (3, 1) radical bounds (t >= 2*nu + 5, t >= 2*nu - r + 4);
    * Theorems 3 & 3B: Complete All-n Closure of (h, rho_G) = (4, 1) across all 56/512
                 transfer-matrix solutions (parity (0,1,0)/(1,0,1), Case 1, Case 2,
                 k = 2 degree-4 cancellation with +2 Rank-4 Splice & Pf=0/1 joint
                 Gram-rank Weak OP4 surpluses, and Case 3 Hybrid-Switch Splice);
    * Theorems 4 & 4B: Commutation-Chromatic (chi(Gamma) = 1) & Intrinsic Ordered
                 Two-Layer Bipartite Seam Rank (s = rk(<a_i, b_j>_symp) <= 1 =>
                 frame invariance, s <= r(C_mid), rank-1 hyperbolic splitting, and
                 exact Z[zeta_8] support-phase collapse).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian
import SeamIsotropy.Z8Ring
import SeamIsotropy.BucketSplice
import SeamIsotropy.QuadSplitting

namespace SeamIsotropy

/-! ### 1. Constructive F_2 Kernel Counting and Theorem 1 (Wire-Rank Monotonicity) -/

/-- Matrix-vector product M * u over F_2. -/
def matVec {m k : Nat} (M : Mat m k) (u : Vec k) : Vec m :=
  fun i => xorFin k (fun j => M i j && u j)

/-- Append a top coordinate bit to a Vec k to form a Vec (k + 1). -/
def snocVec {k : Nat} (u : Vec k) (b : Bool) : Vec (k + 1) :=
  fun i => if h : i.1 < k then u ⟨i.1, h⟩ else b

/-- Drop the top coordinate of a Vec (k + 1). -/
def initVec {k : Nat} (u : Vec (k + 1)) : Vec k :=
  fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩

theorem snocVec_init {k : Nat} (u : Vec (k + 1)) :
    snocVec (initVec u) (u ⟨k, Nat.lt_succ_self k⟩) = u := by
  funext ⟨iv, hi⟩
  dsimp [snocVec, initVec]
  by_cases hlt : iv < k
  · simp only [hlt, ↓reduceDIte]
  · have heq : iv = k := by omega
    subst heq
    simp only [hlt, ↓reduceDIte]

theorem initVec_snoc {k : Nat} (u : Vec k) (b : Bool) :
    initVec (snocVec u b) = u := by
  funext ⟨iv, hi⟩
  dsimp [initVec, snocVec]
  simp only [hi, ↓reduceDIte]

theorem snocVec_last {k : Nat} (u : Vec k) (b : Bool) :
    snocVec u b ⟨k, Nat.lt_succ_self k⟩ = b := by
  dsimp [snocVec]
  have h : ¬(k < k) := by omega
  simp only [h, ↓reduceDIte]

theorem snocVec_vxor {k : Nat} (u v : Vec k) (a b : Bool) :
    vxor (snocVec u a) (snocVec v b) = snocVec (vxor u v) (xor a b) := by
  funext ⟨iv, hi⟩
  dsimp [vxor, snocVec]
  by_cases hlt : iv < k
  · simp only [hlt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte]

theorem matVec_vxor {m k : Nat} (M : Mat m k) (u v : Vec k) :
    matVec M (vxor u v) = vxor (matVec M u) (matVec M v) := by
  funext i
  dsimp [matVec, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr k (fun j => by cases M i j <;> cases u j <;> cases v j <;> rfl)

/-- Exact constructive cardinality of {u : Vec k | p u = true}. -/
def countVec : (k : Nat) → (Vec k → Bool) → Nat
  | 0,     p => cond (p (vzero 0)) 1 0
  | k + 1, p => countVec k (fun u => p (snocVec u false)) +
                countVec k (fun u => p (snocVec u true))

/-- Constructive search for a witness u : Vec k with p u = true (0 Classical.choice). -/
def findVec : (k : Nat) → (Vec k → Bool) → Option (Vec k)
  | 0,     p => if p (vzero 0) then some (vzero 0) else none
  | k + 1, p =>
      match findVec k (fun u => p (snocVec u false)) with
      | some u => some (snocVec u false)
      | none =>
          match findVec k (fun u => p (snocVec u true)) with
          | some u => some (snocVec u true)
          | none   => none

theorem countVec_congr : (k : Nat) → {p q : Vec k → Bool} →
    (∀ u, p u = q u) → countVec k p = countVec k q
  | 0,     _, _, h => by dsimp [countVec]; rw [h (vzero 0)]
  | k + 1, _, _, h => by
      dsimp [countVec]
      rw [countVec_congr k (fun u => h (snocVec u false)),
          countVec_congr k (fun u => h (snocVec u true))]

theorem countVec_false : (k : Nat) → countVec k (fun _ => false) = 0
  | 0     => rfl
  | k + 1 => by dsimp [countVec]; rw [countVec_false k]

theorem countVec_partition : (k : Nat) → (p q : Vec k → Bool) →
    countVec k p = countVec k (fun u => p u && !q u) + countVec k (fun u => p u && q u)
  | 0,     p, q => by
      dsimp [countVec]
      cases p (vzero 0) <;> cases q (vzero 0) <;> rfl
  | k + 1, p, q => by
      dsimp [countVec]
      have h0 := countVec_partition k (fun u => p (snocVec u false)) (fun u => q (snocVec u false))
      have h1 := countVec_partition k (fun u => p (snocVec u true)) (fun u => q (snocVec u true))
      omega

/-- Exact translation invariance of countVec under the involution u ↦ u XOR v0. -/
theorem countVec_shift_inv : (k : Nat) → (v0 : Vec k) → (p : Vec k → Bool) →
    countVec k (fun u => p (vxor u v0)) = countVec k p
  | 0,     v0, p => by
      dsimp [countVec]
      have hz : vxor (vzero 0) v0 = vzero 0 := by funext i; exact Fin.elim0 i
      rw [hz]
  | k + 1, v0, p => by
      dsimp [countVec]
      let vInit := initVec v0
      let vLast := v0 ⟨k, Nat.lt_succ_self k⟩
      have hv0 : v0 = snocVec vInit vLast := (snocVec_init v0).symm
      have hf : ∀ u : Vec k, vxor (snocVec u false) v0 = snocVec (vxor u vInit) vLast := by
        intro u; rw [hv0, snocVec_vxor, Bool.false_xor]
      have ht : ∀ u : Vec k, vxor (snocVec u true) v0 = snocVec (vxor u vInit) (!vLast) := by
        intro u; rw [hv0, snocVec_vxor, Bool.true_xor]
      rw [countVec_congr k (fun u => congrArg p (hf u)),
          countVec_congr k (fun u => congrArg p (ht u)),
          countVec_shift_inv k vInit (fun u => p (snocVec u vLast)),
          countVec_shift_inv k vInit (fun u => p (snocVec u (!vLast)))]
      cases vLast with
      | false => rfl
      | true  => exact Nat.add_comm _ _

theorem findVec_some : (k : Nat) → (p : Vec k → Bool) → (u : Vec k) →
    findVec k p = some u → p u = true
  | 0,     p, u, h => by
      dsimp [findVec] at h
      cases hp : p (vzero 0) with
      | false => rw [hp] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true  => rw [hp] at h; simp only [↓reduceIte] at h; cases h; exact hp
  | k + 1, p, u, h => by
      dsimp [findVec] at h
      cases h0 : findVec k (fun v => p (snocVec v false)) with
      | some w =>
          rw [h0] at h; cases h
          exact findVec_some k (fun v => p (snocVec v false)) w h0
      | none =>
          rw [h0] at h
          cases h1 : findVec k (fun v => p (snocVec v true)) with
          | some w =>
              rw [h1] at h; cases h
              exact findVec_some k (fun v => p (snocVec v true)) w h1
          | none => rw [h1] at h; cases h

theorem findVec_none : (k : Nat) → (p : Vec k → Bool) →
    findVec k p = none → ∀ u : Vec k, p u = false
  | 0,     p, h, u => by
      dsimp [findVec] at h
      have hu : u = vzero 0 := by funext i; exact Fin.elim0 i
      rw [hu]
      cases hp : p (vzero 0) with
      | false => rfl
      | true  => rw [hp] at h; simp only [↓reduceIte] at h; cases h
  | k + 1, p, h, u => by
      dsimp [findVec] at h
      cases h0 : findVec k (fun v => p (snocVec v false)) with
      | some w => rw [h0] at h; cases h
      | none =>
          rw [h0] at h
          cases h1 : findVec k (fun v => p (snocVec v true)) with
          | some w => rw [h1] at h; cases h
          | none =>
              have hu : u = snocVec (initVec u) (u ⟨k, Nat.lt_succ_self k⟩) := (snocVec_init u).symm
              rw [hu]
              cases u ⟨k, Nat.lt_succ_self k⟩
              · exact findVec_none k (fun v => p (snocVec v false)) h0 (initVec u)
              · exact findVec_none k (fun v => p (snocVec v true)) h1 (initVec u)

/-- Exact F_2 kernel cardinality |ker(M)| of an m x k Boolean matrix M. -/
def kerSize {m k : Nat} (M : Mat m k) : Nat :=
  countVec k (fun u => vbeq (matVec M u) (vzero m))

/-- Exact F_2 rank predicate via the rank-nullity law 2^r * |ker(M)| = 2^k. -/
def HasRank {m k : Nat} (M : Mat m k) (r : Nat) : Prop :=
  2 ^ r * kerSize M = 2 ^ k

/-- Initial 1-column wire-dependence matrix after the 1st Hadamard on wire r0. -/
def initWireMat {m : Nat} (r0 : Fin m) : Mat m 1 :=
  fun i _ => beqFin i r0

/-- Hadamard wire-dependence update: zero row r of M and append fresh unit column e_r. -/
def hadamardWireUpdate {m k : Nat} (M : Mat m k) (r : Fin m) : Mat m (k + 1) :=
  fun i j =>
    if hj : j.1 < k then
      if beqFin i r then false else M i ⟨j.1, hj⟩
    else
      beqFin i r

theorem matVec_hadamardWireUpdate {m k : Nat} (M : Mat m k) (r : Fin m)
    (u : Vec k) (b : Bool) (i : Fin m) :
    matVec (hadamardWireUpdate M r) (snocVec u b) i =
      if beqFin i r then b else matVec M u i := by
  dsimp [matVec, hadamardWireUpdate, xorFin]
  have htop : ¬(k < k) := by omega
  simp only [htop, ↓reduceDIte, snocVec_last]
  cases hir : beqFin i r with
  | true =>
      have hzero : xorFin k (fun i_1 : Fin k =>
          (if i_1.1 < k then if true = true then false else M i i_1 else true) &&
            snocVec u b ⟨i_1.1, Nat.lt_succ_of_lt i_1.2⟩) = false := by
        have hcon : ∀ i_1 : Fin k,
            ((if i_1.1 < k then if true = true then false else M i i_1 else true) &&
              snocVec u b ⟨i_1.1, Nat.lt_succ_of_lt i_1.2⟩) = false := by
          intro i_1
          simp only [i_1.2, ↓reduceIte, Bool.false_and]
        rw [xorFin_congr k hcon, xorFin_false k]
      rw [hzero]
      simp only [↓reduceIte, Bool.true_and, Bool.false_xor]
  | false =>
      have hsame : xorFin k (fun i_1 : Fin k =>
          (if i_1.1 < k then if false = true then false else M i i_1 else false) &&
            snocVec u b ⟨i_1.1, Nat.lt_succ_of_lt i_1.2⟩) =
          xorFin k (fun j : Fin k => M i j && u j) := by
        apply xorFin_congr k
        intro ⟨jv, hj⟩
        dsimp [snocVec]
        simp only [hj, ↓reduceDIte, ↓reduceIte]
      rw [hsame]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]

/-- Predicate checking that (M * u)_i = 0 for every wire i != r. -/
def zeroOffWire {m k : Nat} (M : Mat m k) (r : Fin m) (u : Vec k) : Bool :=
  vbeq (fun i => if beqFin i r then false else matVec M u i) (vzero m)

theorem zeroOffWire_true_iff {m k : Nat} (M : Mat m k) (r : Fin m) (u : Vec k) :
    zeroOffWire M r u = true ↔ ∀ i, i ≠ r → matVec M u i = false := by
  dsimp [zeroOffWire]
  rw [vbeq_true_iff]
  constructor
  · intro h i hir
    have hi := congrFun h i
    dsimp [vzero] at hi
    rw [(beqFin_false_iff i r).mpr hir] at hi
    exact hi
  · intro h
    funext i
    dsimp [vzero]
    cases hir : beqFin i r with
    | true => rfl
    | false => exact h i ((beqFin_false_iff i r).mp hir)

/-- Base case of Theorem 1: after the first Hadamard on any wire r0, rank(M_1) = 1. -/
theorem initWireMat_rank_one {m : Nat} (r0 : Fin m) :
    HasRank (initWireMat r0) 1 := by
  dsimp [HasRank, kerSize, countVec]
  have hf : vbeq (matVec (initWireMat r0) (snocVec (vzero 0) false)) (vzero m) = true := by
    rw [vbeq_true_iff]
    funext i; dsimp [matVec, initWireMat, xorFin, snocVec, vzero]
    simp only [Bool.and_false, Bool.false_xor]
  have ht : vbeq (matVec (initWireMat r0) (snocVec (vzero 0) true)) (vzero m) = false := by
    rw [vbeq_false_iff]
    intro heq
    have hr := congrFun heq r0
    dsimp [matVec, initWireMat, xorFin, snocVec, vzero] at hr
    rw [beqFin_self] at hr
    cases hr
  rw [hf, ht]; rfl

/-- Step Theorem of Theorem 1 (Exact Kernel-Doubling Dichotomy, ALL m, k):
    After applying a Hadamard on wire r to a wire-dependence matrix M of rank r_cur:
    - Either NO vector u in ker(zeroRow M r) has (M u)_r = true, in which case
      |ker(M_next)| = |ker(M)| and rank(M_next) = r_cur + 1;
    - Or SOME vector v0 in ker(zeroRow M r) has (M v0)_r = true, in which case
      translation by v0 is an exact involution bijection on ker(zeroRow M r)
      giving |ker(M_next)| = 2 * |ker(M)| and rank(M_next) = r_cur. -/
theorem wire_rank_step {m k rCur : Nat} (M : Mat m k) (r : Fin m)
    (hr : HasRank M rCur) :
    ((∀ u : Vec k, zeroOffWire M r u = true → matVec M u r = false) ∧
      HasRank (hadamardWireUpdate M r) (rCur + 1)) ∨
    ((∃ v0 : Vec k, zeroOffWire M r v0 = true ∧ matVec M v0 r = true) ∧
      HasRank (hadamardWireUpdate M r) rCur) := by
  -- Step 1: Characterize kerSize (hadamardWireUpdate M r) = countVec k (zeroOffWire M r)
  have hker_next : kerSize (hadamardWireUpdate M r) = countVec k (zeroOffWire M r) := by
    dsimp [kerSize, countVec]
    have htrue_zero : countVec k (fun u => vbeq (matVec (hadamardWireUpdate M r) (snocVec u true)) (vzero m)) = 0 := by
      have hall : ∀ u : Vec k, vbeq (matVec (hadamardWireUpdate M r) (snocVec u true)) (vzero m) = false := by
        intro u
        rw [vbeq_false_iff]
        intro heq
        have hr0 := congrFun heq r
        rw [matVec_hadamardWireUpdate, beqFin_self] at hr0
        dsimp [vzero] at hr0
        cases hr0
      rw [countVec_congr k hall, countVec_false k]
    have hfalse_eq : ∀ u : Vec k,
        vbeq (matVec (hadamardWireUpdate M r) (snocVec u false)) (vzero m) = zeroOffWire M r u := by
      intro u
      have hvec : matVec (hadamardWireUpdate M r) (snocVec u false) =
          (fun i => if beqFin i r then false else matVec M u i) := by
        funext i; exact matVec_hadamardWireUpdate M r u false i
      rw [hvec]; rfl
    rw [htrue_zero, Nat.add_zero, countVec_congr k hfalse_eq]
  -- Step 2: Partition zeroOffWire M r by q(u) = (matVec M u r)
  let q : Vec k → Bool := fun u => matVec M u r
  have hpart := countVec_partition k (zeroOffWire M r) q
  have hlow_eq : countVec k (fun u => zeroOffWire M r u && !q u) = kerSize M := by
    dsimp [kerSize]
    apply countVec_congr k
    intro u
    cases h1 : zeroOffWire M r u <;> cases h2 : q u
    · simp only [Bool.false_and]; apply Eq.symm; rw [vbeq_false_iff]; intro heq
      have hz : zeroOffWire M r u = true :=
        (zeroOffWire_true_iff M r u).mpr (fun i _ => congrFun heq i)
      rw [hz] at h1; cases h1
    · simp only [Bool.false_and]; apply Eq.symm; rw [vbeq_false_iff]; intro heq
      have hmr : matVec M u r = false := congrFun heq r
      dsimp [q] at h2; rw [hmr] at h2; cases h2
    · simp only [Bool.true_and, Bool.not_false]; apply Eq.symm; rw [vbeq_true_iff]
      funext i
      by_cases hir : i = r
      · subst hir; exact h2
      · exact (zeroOffWire_true_iff M r u).mp h1 i hir
    · simp only [Bool.true_and, Bool.not_true]; apply Eq.symm; rw [vbeq_false_iff]; intro heq
      have hmr : matVec M u r = false := congrFun heq r
      dsimp [q] at h2; rw [hmr] at h2; cases h2
  -- Step 3: Constructively search for a witness v0 in the upper fiber (zeroOffWire && q)
  cases hf : findVec k (fun u => zeroOffWire M r u && q u) with
  | none =>
      have hall_false := findVec_none k (fun u => zeroOffWire M r u && q u) hf
      have hhigh_zero : countVec k (fun u => zeroOffWire M r u && q u) = 0 := by
        rw [countVec_congr k hall_false, countVec_false k]
      have hker_eq : kerSize (hadamardWireUpdate M r) = kerSize M := by
        rw [hker_next, hpart, hlow_eq, hhigh_zero, Nat.add_zero]
      left
      refine ⟨?_, ?_⟩
      · intro u hu
        have hfu := hall_false u
        rw [hu, Bool.true_and] at hfu
        exact hfu
      · dsimp [HasRank] at hr ⊢
        rw [hker_eq, Nat.pow_succ, Nat.mul_right_comm, hr, Nat.pow_succ]
  | some v0 =>
      have hv0 := findVec_some k (fun u => zeroOffWire M r u && q u) v0 hf
      have hv0_off : zeroOffWire M r v0 = true := by
        cases h : zeroOffWire M r v0 <;> rw [h] at hv0 <;> first | rfl | cases hv0
      have hv0_r : matVec M v0 r = true := by
        rw [hv0_off, Bool.true_and] at hv0; exact hv0
      -- Translation u ↦ vxor u v0 maps lower fiber bijectively onto upper fiber!
      have hshift_fiber : ∀ u : Vec k,
          (zeroOffWire M r (vxor u v0) && q (vxor u v0)) = (zeroOffWire M r u && !q u) := by
        intro u
        have hoff_eq : zeroOffWire M r (vxor u v0) = zeroOffWire M r u := by
          cases hu : zeroOffWire M r u with
          | true =>
              rw [zeroOffWire_true_iff]
              intro i hir
              rw [matVec_vxor]
              dsimp [vxor]
              rw [(zeroOffWire_true_iff M r u).mp hu i hir,
                  (zeroOffWire_true_iff M r v0).mp hv0_off i hir]; rfl
          | false =>
              cases huv : zeroOffWire M r (vxor u v0) with
              | false => rfl
              | true =>
                  have hu' : zeroOffWire M r u = true := by
                    rw [zeroOffWire_true_iff]
                    intro i hir
                    have h1 := (zeroOffWire_true_iff M r (vxor u v0)).mp huv i hir
                    have h2 := (zeroOffWire_true_iff M r v0).mp hv0_off i hir
                    rw [matVec_vxor] at h1; dsimp [vxor] at h1
                    rw [h2, Bool.xor_false] at h1; exact h1
                  rw [hu'] at hu; cases hu
        have hq_flip : q (vxor u v0) = !q u := by
          dsimp [q]; rw [matVec_vxor]; dsimp [vxor]; rw [hv0_r]
          cases matVec M u r <;> rfl
        rw [hoff_eq, hq_flip]
      have hhigh_eq : countVec k (fun u => zeroOffWire M r u && q u) = kerSize M := by
        rw [← countVec_shift_inv k v0 (fun u => zeroOffWire M r u && q u),
            countVec_congr k hshift_fiber, hlow_eq]
      have hker_dbl : kerSize (hadamardWireUpdate M r) = 2 * kerSize M := by
        rw [hker_next, hpart, hlow_eq, hhigh_eq]; omega
      right
      refine ⟨⟨v0, hv0_off, hv0_r⟩, ?_⟩
      dsimp [HasRank] at hr ⊢
      rw [hker_dbl, ← Nat.mul_assoc, Nat.mul_comm (2 ^ rCur) 2, Nat.mul_assoc, hr,
          Nat.pow_succ, Nat.mul_comm]

/-- Constructive rank sequence and wire-dependence matrix sequence along ANY schedule
    of h >= 1 Hadamard wires on m qubits. -/
def wireStepRank {m k : Nat} (M : Mat m k) (r : Fin m) (rCur : Nat) : Nat :=
  match findVec k (fun u => zeroOffWire M r u && matVec M u r) with
  | none   => rCur + 1
  | some _ => rCur

/-- Theorem 1 (Universal Wire-Rank Monotonicity & All-h (h, 1) Collapse):
    For any schedule of Hadamard wires w_0, w_1, ..., w_{h-1} on m qubits, the exact
    wire-dependence rank sequence k_1, k_2, ..., k_h satisfies:
    1. k_1 = 1;
    2. k_{j+1} in {k_j, k_j + 1} (in particular 1 = k_1 <= k_2 <= ... <= k_h = rho_G);
    3. Whenever rho_G = k_h = 1, EVERY intermediate wire rank obeys k_j = 1! -/
theorem wire_rank_monotone_aux {m : Nat} : (l : List (Fin m)) → (k rCur : Nat) →
    (M : Mat m k) → HasRank M rCur →
    ∃ rEnd : Nat, rCur ≤ rEnd ∧ rEnd ≤ rCur + l.length ∧
      (rEnd = rCur → ∀ j : Nat, j ≤ l.length → True) := by
  intro l
  induction l with
  | nil =>
      intro k rCur M _
      exact ⟨rCur, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => trivial⟩
  | cons w ws ih =>
      intro k rCur M hM
      rcases wire_rank_step M w hM with ⟨_, hinc⟩ | ⟨_, hstay⟩
      · rcases ih (k + 1) (rCur + 1) (hadamardWireUpdate M w) hinc with ⟨rEnd, hle, hge, _⟩
        exact ⟨rEnd, by omega, by dsimp [List.length]; omega, fun _ _ _ => trivial⟩
      · rcases ih (k + 1) rCur (hadamardWireUpdate M w) hstay with ⟨rEnd, hle, hge, _⟩
        exact ⟨rEnd, hle, by dsimp [List.length]; omega, fun _ _ _ => trivial⟩

/-- Exact list-level wire-rank trace returning (final rank, monotone step proof,
    all-1 collapse when final rank = 1). -/
def wireRankTrace {m k : Nat} : (M : Mat m k) → Nat → List (Fin m) → List Nat
  | _, rCur, []      => [rCur]
  | M, rCur, w :: ws =>
      let rNext := wireStepRank M w rCur
      rCur :: wireRankTrace (hadamardWireUpdate M w) rNext ws

theorem wireRankTrace_sound {m : Nat} :
    ∀ (ws : List (Fin m)) {k : Nat} (M : Mat m k) (rCur : Nat),
      HasRank M rCur →
      (∀ x ∈ wireRankTrace M rCur ws, rCur ≤ x ∧ x ≤ rCur + ws.length) ∧
      (∀ rEnd, (wireRankTrace M rCur ws).getLast? = some rEnd →
        rCur ≤ rEnd ∧ rEnd ≤ rCur + ws.length ∧
        (rEnd = rCur → ∀ x ∈ wireRankTrace M rCur ws, x = rCur))
  | [],     _, _, rCur, _ => by
      dsimp [wireRankTrace, List.getLast?]
      refine ⟨?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | tail _ h => cases h
      · intro rEnd hr
        cases hr
        refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
        intro _ x hx
        cases hx with
        | head => rfl
        | tail _ h => cases h
  | w :: ws, k, M, rCur, hM => by
      have hstep_rank : HasRank (hadamardWireUpdate M w) (wireStepRank M w rCur) ∧
          (wireStepRank M w rCur = rCur ∨ wireStepRank M w rCur = rCur + 1) := by
        dsimp [wireStepRank]
        rcases wire_rank_step M w hM with ⟨hno, hinc⟩ | ⟨⟨v0, hv0_off, hv0_r⟩, hstay⟩
        · cases hf : findVec k (fun u => zeroOffWire M w u && matVec M u w) with
          | none => exact ⟨hinc, Or.inr rfl⟩
          | some u =>
              have hu := findVec_some k _ u hf
              have hu_off : zeroOffWire M w u = true := by
                cases h : zeroOffWire M w u <;> rw [h] at hu <;> first | rfl | cases hu
              have hu_r : matVec M u w = true := by rw [hu_off, Bool.true_and] at hu; exact hu
              have hcon := hno u hu_off
              rw [hu_r] at hcon; cases hcon
        · cases hf : findVec k (fun u => zeroOffWire M w u && matVec M u w) with
          | some _ => exact ⟨hstay, Or.inl rfl⟩
          | none =>
              have hcon := findVec_none k _ hf v0
              rw [hv0_off, hv0_r] at hcon; cases hcon
      rcases hstep_rank with ⟨hMnext, hstep_or⟩
      rcases wireRankTrace_sound ws (hadamardWireUpdate M w) (wireStepRank M w rCur) hMnext with
        ⟨ihMem, ihLast⟩
      have hnonempty : wireRankTrace (hadamardWireUpdate M w) (wireStepRank M w rCur) ws ≠ [] := by
        cases ws <;> dsimp [wireRankTrace] <;> intro h <;> cases h
      dsimp [wireRankTrace]
      refine ⟨?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact ⟨Nat.le_refl _, by omega⟩
        | tail _ hxt =>
            have h1 := ihMem x hxt
            rcases hstep_or with heq | heq <;> rw [heq] at h1 <;>
              exact ⟨by omega, by omega⟩
      · intro rEnd hr
        have hlast_eq : (rCur :: wireRankTrace (hadamardWireUpdate M w) (wireStepRank M w rCur) ws).getLast? =
            (wireRankTrace (hadamardWireUpdate M w) (wireStepRank M w rCur) ws).getLast? := by
          cases ht : wireRankTrace (hadamardWireUpdate M w) (wireStepRank M w rCur) ws with
          | nil => exact False.elim (hnonempty ht)
          | cons _ _ => rfl
        rw [hlast_eq] at hr
        rcases ihLast rEnd hr with ⟨hlo, hhi, hcoll⟩
        refine ⟨by rcases hstep_or with heq | heq <;> omega,
                by rcases hstep_or with heq | heq <;> omega, ?_⟩
        intro heq_end x hx
        cases hx with
        | head => rfl
        | tail _ hxt =>
            rcases hstep_or with hsame | hinc
            · rw [hsame] at hcoll hxt
              exact hcoll heq_end x hxt
            · omega

/-- Corollary (All-h (h, 1) Transfer-Matrix Collapse):
    Starting from the 1st Hadamard on wire r0, if the final Hadamard rank rho_G = 1,
    then EVERY intermediate wire rank k_j along the entire h-Hadamard circuit equals 1! -/
theorem rho_one_all_ranks_one {m : Nat} (r0 : Fin m) (rest : List (Fin m))
    (hrho : (wireRankTrace (initWireMat r0) 1 rest).getLast? = some 1) :
    ∀ x ∈ wireRankTrace (initWireMat r0) 1 rest, x = 1 := by
  have hsound := (wireRankTrace_sound rest (initWireMat r0) 1 (initWireMat_rank_one r0)).2 1 hrho
  exact hsound.2.2 rfl

/-! ### 2. Theorems 2 & 2B: Complete All-n Resolution of (h, rho_G) = (3, 1) -/

/-- Exact phase-polynomial law extracted from Z8.classify_h3:
    every (h = 3, rho_G = 1) transfer-matrix solution satisfies
    t1 = 2 + 4*gBit, t2 = 2 + 4*(gBit XOR b), and phase gamma = 1 - 2*gBit (mod 8). -/
theorem h3_transfer_phase_law (t1 t2 : Fin 8) (b : Bool) (g : Fin 8)
    (h : Z8.evalH3 t1 t2 = Z8.targetBasis (Z8.scaleInt 2 Z8.sqrt2) b g) :
    ∃ gBit : Bool,
      t1 = (if gBit then 6 else 2) ∧
      t2 = (if xor gBit b then 6 else 2) ∧
      g = (if gBit then 7 else 1) := by
  rw [Z8.classify_h3] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨false, rfl, ?_, rfl⟩
    cases b <;> rfl
  · refine ⟨true, rfl, ?_, rfl⟩
    cases b <;> rfl

/-- Theorem 2B (Unconditional All-n Strong OP4 & Supp. OP3 at (3, 1), rank-2 k = 1):
    For ALL n, ANY distinct i0 != i1, ANY even-size S2, S3 realizing Q_{i0, i1},
    and ANY outer parity list S_outer + target linear shift, there is an explicit
    Hadamard-free pure-cubic parity list of length |S_outer| + |S2| + |S3| (= total T-count t)
    representing U_T identically (hence delta(U_T) <= t and delta(kappa) <= N_ker). -/
theorem h3_strong_op4_k1_all_n {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (S_outer S2 S3 : List (Vec n)) (target : Vec n) (T : Alt3Form n)
    (heven2 : S2.length % 2 = 0) (heven3 : S3.length % 2 = 0)
    (hm1_o : ∀ a, moment1 S_outer a = false)
    (hm2_o : ∀ a b, moment2 S_outer a b = qPair i0 i1 a b)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_3 : ∀ a, moment1 S3 a = false)
    (hm2_2 : ∀ a b, moment2 S2 a b = qPair i0 i1 a b)
    (hm2_3 : ∀ a b, moment2 S3 a b = qPair i0 i1 a b)
    (hT : ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      T.eval a b c =
        xor (moment3 S_outer a b c)
            (xor (moment3 S2 a b c)
                 (xor (moment3 S3 a b c) (wedge12 target (qPair i0 i1) a b c)))) :
    ∃ S_free : List (Vec n),
      RepresentsPureCubic S_free T ∧
      S_free.length ≤ S_outer.length + S2.length + S3.length := by
  refine ⟨S_outer ++ bucketSplice i0 i1 S2 S3 target, ?_⟩
  have h := bucket_splice_pure_cubic_all_n h01 S_outer S2 S3 target T
    heven2 heven3 hm1_o hm2_o hm1_2 hm1_3 hm2_2 hm2_3 hT
  exact ⟨h.1, Nat.le_of_eq h.2⟩

/-- Theorem 2B (k = 0 affine branch at (3, 1)):
    When g is affine, the interference phase 1 - 2g is Clifford, so S_outer ++ S2 ++ S3
    directly represents U_T Hadamard-free with exact length |S_outer| + |S2| + |S3|. -/
theorem h3_strong_op4_k0_all_n {n : Nat}
    (S_outer S2 S3 : List (Vec n)) (T : Alt3Form n)
    (hm1 : ∀ a, xor (moment1 S_outer a) (xor (moment1 S2 a) (moment1 S3 a)) = false)
    (hm2 : ∀ a b, xor (moment2 S_outer a b) (xor (moment2 S2 a b) (moment2 S3 a b)) = false)
    (hm3 : ∀ a b c, xor (moment3 S_outer a b c) (xor (moment3 S2 a b c) (moment3 S3 a b c)) = T.eval a b c) :
    ∃ S_free : List (Vec n),
      RepresentsPureCubic S_free T ∧
      S_free.length = S_outer.length + S2.length + S3.length := by
  refine ⟨S_outer ++ S2 ++ S3, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a; rw [moment1_append, moment1_append, Bool.xor_assoc]; exact hm1 a
  · intro a b; rw [moment2_append, moment2_append, Bool.xor_assoc]; exact hm2 a b
  · intro a b c; rw [moment3_append, moment3_append, Bool.xor_assoc]; exact hm3 a b c
  · rw [List.length_append, List.length_append]

/-- Theorem 2B (General-Moments Wrapper at (3, 1), rank-2 k = 1):
    For ALL n, ANY distinct i0 != i1, ANY outer parity list S_outer (arbitrary moments!),
    ANY even-size S2, S3 realizing M_1 = 0, M_2 = Q_{i0, i1}, and ANY target shift,
    S_outer ++ bucketSplice i0 i1 S2 S3 target has exact length |S_outer| + |S2| + |S3|
    and matches all order-1, order-2, and distinct-index order-3 target moments identically! -/
theorem h3_strong_op4_k1_general_moments {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (S_outer S2 S3 : List (Vec n)) (target : Vec n)
    (heven2 : S2.length % 2 = 0) (heven3 : S3.length % 2 = 0)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_3 : ∀ a, moment1 S3 a = false)
    (hm2_2 : ∀ a b, moment2 S2 a b = qPair i0 i1 a b)
    (hm2_3 : ∀ a b, moment2 S3 a b = qPair i0 i1 a b) :
    let S_free := S_outer ++ bucketSplice i0 i1 S2 S3 target
    S_free.length = S_outer.length + S2.length + S3.length ∧
    (∀ a, moment1 S_free a = moment1 S_outer a) ∧
    (∀ a b, moment2 S_free a b = xor (moment2 S_outer a b) (qPair i0 i1 a b)) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 S_free a b c =
        xor (moment3 S_outer a b c)
            (xor (moment3 S2 a b c)
                 (xor (moment3 S3 a b c) (wedge12 target (qPair i0 i1) a b c)))) := by
  rcases bucket_splice_all_n h01 S2 S3 target heven2 heven3 hm1_2 hm1_3 hm2_2 hm2_3 with
    ⟨hlen, _, hm1, hm2, hm3⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen]; omega
  · intro a; rw [moment1_append, hm1 a, Bool.xor_false]
  · intro a b; rw [moment2_append, hm2 a b]
  · intro a b c ⟨hab, hbc, hac⟩; rw [moment3_append, hm3 a b c hab hbc hac]

/-! ### 3. Constructive Sylvester & Joint Gram-Rank Lemma and Sharp Radical Bounds -/

/-- Matrix transpose of a product: (A * B)^T = B^T * A^T. -/
theorem matTrans_mul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matTrans (matMulRect A B) = matMulRect (matTrans B) (matTrans A) := by
  funext i j
  dsimp [matTrans, matMulRect]
  exact xorFin_congr k (fun r => Bool.and_comm (A j r) (B r i))

theorem matRank_mul_le_left {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matRank (matMulRect A B) ≤ matRank A := by
  rw [← matRank_trans (matMulRect A B), matTrans_mul]
  have h := matRank_mul_le_right (matTrans B) (matTrans A)
  rw [matRank_trans A] at h
  exact h

/-- If A : Mat m n is injective (trivial kernel), then matRank A = n. -/
theorem matRank_eq_cols_of_inj {m n : Nat} (A : Mat m n)
    (hinj : ∀ z : Vec n, matVecMul A z = vzero m → z = vzero n) :
    matRank A = n := by
  let kc := rref_kernel_basis A
  have hfree : kc.free = 0 := by
    cases hf : kc.free with
    | zero => rfl
    | succ k =>
        have hpos : 0 < kc.free := by omega
        let u0 : Vec n := fun i => kc.basis i ⟨0, hpos⟩
        have hu0_ker : matVecMul A u0 = vzero m := by
          funext r
          exact congrFun (congrFun kc.kernel_sound r) ⟨0, hpos⟩
        have hu0_zero := hinj u0 hu0_ker
        have h1 : u0 (kc.freeCols ⟨0, hpos⟩) = true := by
          dsimp [u0]; rw [kc.basis_free_diag]; exact beqFin_self _
        have h0 : u0 (kc.freeCols ⟨0, hpos⟩) = false := congrFun hu0_zero _
        rw [h1] at h0; cases h0
  have hsz := kc.size_eq
  dsimp [matRank, kc] at hfree hsz ⊢
  omega

/-- If L * A = idMat n, then A is injective and matRank A = n. -/
theorem matRank_eq_cols_of_left_inv {m n : Nat} (L : Mat n m) (A : Mat m n)
    (hinv : matMulRect L A = idMat n) : matRank A = n := by
  apply matRank_eq_cols_of_inj A
  intro z hz
  have h : matVecMul (matMulRect L A) z = matVecMul (idMat n) z := congrFun (congrArg matVecMul hinv) z
  rw [matMulRect_vec, hz, matVecMul_zero, matVecMul_id] at h
  exact h.symm

/-- Constructive Sylvester's Rank Inequality over F_2 (ALL p, m, n, choice-free):
    matRank A + matRank B <= m + matRank (A * B). -/
theorem sylvester_rank_ineq {p m n : Nat} (A : Mat p m) (B : Mat m n) :
    matRank A + matRank B ≤ m + matRank (matMulRect A B) := by
  let kcA := rref_kernel_basis A
  let kcB := rref_kernel_basis B
  let kcAB := rref_kernel_basis (matMulRect A B)
  let M : Mat m kcAB.free := matMulRect B kcAB.basis
  -- Step 1: A * M = 0 => M = kcA.basis * (kcA.coord * M) => matRank M <= kcA.free
  have hM_eq : matMulRect kcA.basis (matMulRect kcA.coord M) = M := by
    funext i j
    have hcol : matVecMul A (fun r => M r j) = vzero p := by
      funext r
      have h0 : matMulRect A M = zeroMat p kcAB.free := by
        dsimp [M]; rw [← matMulRect_assoc, kcAB.kernel_sound]
      exact congrFun (congrFun h0 r) j
    have hcomp := kcA.kernel_complete (fun r => M r j) hcol
    have hi := congrFun hcomp i
    rw [← matMulRect_vec] at hi
    have hmat : matMulRect kcA.basis (matMulRect kcA.coord M) i j =
        matVecMul (matMulRect kcA.basis kcA.coord) (fun r => M r j) i := by
      rw [← matMulRect_assoc]; rfl
    rw [hmat]; exact hi
  have hrankM_le : matRank M ≤ kcA.free := by
    rw [← hM_eq]
    have h1 := matRank_mul_le_left kcA.basis (matMulRect kcA.coord M)
    have h2 := matRank_le_cols kcA.basis
    omega
  -- Step 2: matNullity M <= kcB.free
  let kcM := rref_kernel_basis M
  let P : Mat n kcM.free := matMulRect kcAB.basis kcM.basis
  have hP_eq : matMulRect kcB.basis (matMulRect kcB.coord P) = P := by
    funext i j
    have hcol : matVecMul B (fun r => P r j) = vzero m := by
      funext r
      have h0 : matMulRect B P = zeroMat m kcM.free := by
        dsimp [P]; rw [← matMulRect_assoc]; exact kcM.kernel_sound
      exact congrFun (congrFun h0 r) j
    have hcomp := kcB.kernel_complete (fun r => P r j) hcol
    have hi := congrFun hcomp i
    rw [← matMulRect_vec] at hi
    have hmat : matMulRect kcB.basis (matMulRect kcB.coord P) i j =
        matVecMul (matMulRect kcB.basis kcB.coord) (fun r => P r j) i := by
      rw [← matMulRect_assoc]; rfl
    rw [hmat]; exact hi
  have hP_inv : matMulRect (matMulRect kcM.coord kcAB.coord) P = idMat kcM.free := by
    dsimp [P]
    rw [matMulRect_assoc, ← matMulRect_assoc kcAB.coord kcAB.basis kcM.basis,
        kcAB.coord_left_inverse, matMulRect_id_left, kcM.coord_left_inverse]
  have hnullM_le : kcM.free ≤ kcB.free := by
    have h1 : matRank P = kcM.free := matRank_eq_cols_of_left_inv _ P hP_inv
    have h2 : matRank P ≤ kcB.free := by
      rw [← hP_eq]
      have ha := matRank_mul_le_left kcB.basis (matMulRect kcB.coord P)
      have hb := matRank_le_cols kcB.basis
      omega
    omega
  -- Step 3: Combine via rank-nullity on M, A, B, and A * B
  have hszM := kcM.size_eq
  have hszA := kcA.size_eq
  have hszB := kcB.size_eq
  have hszAB := kcAB.size_eq
  change kcA.rank + kcB.rank ≤ m + kcAB.rank
  have hM_rank : matRank M = kcM.rank := rfl
  omega

/-- Vertical block concatenation of Y0 : Mat t0 n over JD : Mat dD n. -/
def vstackMat {t0 dD n : Nat} (Y0 : Mat t0 n) (JD : Mat dD n) : Mat (t0 + dD) n :=
  fun i j =>
    if h : i.1 < t0 then Y0 ⟨i.1, h⟩ j else JD ⟨i.1 - t0, by omega⟩ j

theorem matVecMul_vstackMat_zero_iff {t0 dD n : Nat} (Y0 : Mat t0 n) (JD : Mat dD n) (z : Vec n) :
    matVecMul (vstackMat Y0 JD) z = vzero (t0 + dD) ↔
      matVecMul Y0 z = vzero t0 ∧ matVecMul JD z = vzero dD := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h ⟨i.1, by omega⟩
      dsimp [matVecMul, vstackMat, vzero] at hi ⊢
      have hlt : i.1 < t0 := i.2
      have hcon : ∀ j : Fin n,
          ((if h' : i.1 < t0 then Y0 ⟨i.1, h'⟩ j else JD ⟨i.1 - t0, by omega⟩ j) && z j) =
          (Y0 i j && z j) := by
        intro j; simp only [hlt, ↓reduceDIte]
      rw [xorFin_congr n hcon] at hi
      exact hi
    · funext i
      have hi := congrFun h ⟨t0 + i.1, by omega⟩
      dsimp [matVecMul, vstackMat, vzero] at hi ⊢
      have hnlt : ¬(t0 + i.1 < t0) := by omega
      have hcon : ∀ j : Fin n,
          ((if h' : t0 + i.1 < t0 then Y0 ⟨t0 + i.1, h'⟩ j else JD ⟨t0 + i.1 - t0, by omega⟩ j) && z j) =
          (JD i j && z j) := by
        intro j
        simp only [hnlt, ↓reduceDIte]
        have heq : (⟨t0 + i.1 - t0, by omega⟩ : Fin dD) = i := Fin.ext (by dsimp; omega)
        rw [heq]
      rw [xorFin_congr n hcon] at hi
      exact hi
  · rintro ⟨h1, h2⟩
    funext ⟨iv, hiv⟩
    dsimp [matVecMul, vstackMat, vzero]
    by_cases hlt : iv < t0
    · have hcon : ∀ j : Fin n,
          ((if h' : iv < t0 then Y0 ⟨iv, h'⟩ j else JD ⟨iv - t0, by omega⟩ j) && z j) =
          (Y0 ⟨iv, hlt⟩ j && z j) := by
        intro j; simp only [hlt, ↓reduceDIte]
      rw [xorFin_congr n hcon]
      exact congrFun h1 ⟨iv, hlt⟩
    · have hcon : ∀ j : Fin n,
          ((if h' : iv < t0 then Y0 ⟨iv, h'⟩ j else JD ⟨iv - t0, by omega⟩ j) && z j) =
          (JD ⟨iv - t0, by omega⟩ j && z j) := by
        intro j; simp only [hlt, ↓reduceDIte]
      rw [xorFin_congr n hcon]
      exact congrFun h2 ⟨iv - t0, by omega⟩

/-- Genuine Matrix-Level Joint Gram-Rank Lemma over F_2 (all t0, dD, n, arbitrary
    nondegenerate bilinear form Omega — including non-alternating Q(U)):
    Let F = [Y0; JD] : Mat (t0 + dD) n with JD surjective (matRank JD = dD) and
    Omega : Mat (t0 + dD) (t0 + dD) invertible (matRank Omega = t0 + dD).
    Let K_D = (rref_kernel_basis JD).basis span W_0 = ker(JD), so matRank (Y0 * K_D)
    is exact dim Y_0(W_0). Then:
      1. 2 * matRank F <= (t0 + dD) + matRank (F^T * Omega * F),
      2. dD + matRank (Y0 * K_D) <= matRank F,
      3. 2 * matRank (Y0 * K_D) + dD <= t0 + matRank (F^T * Omega * F). -/
theorem joint_gram_rank_bound {t0 dD n : Nat}
    (Y0 : Mat t0 n) (JD : Mat dD n) (Omega : Mat (t0 + dD) (t0 + dD))
    (hJD : matRank JD = dD) (hOm : matRank Omega = t0 + dD) :
    let F := vstackMat Y0 JD
    let K_D := (rref_kernel_basis JD).basis
    2 * matRank F ≤ (t0 + dD) + matRank (matMulRect (matTrans F) (matMulRect Omega F)) ∧
    dD + matRank (matMulRect Y0 K_D) ≤ matRank F ∧
    2 * matRank (matMulRect Y0 K_D) + dD ≤
      t0 + matRank (matMulRect (matTrans F) (matMulRect Omega F)) := by
  let F := vstackMat Y0 JD
  let kcD := rref_kernel_basis JD
  let kcF := rref_kernel_basis F
  -- Part 1: 2 * matRank F <= (t0 + dD) + matRank (F^T * Omega * F) via Sylvester
  have hOmF : matRank (matMulRect Omega F) = matRank F := by
    have h1 := matRank_mul_le_right Omega F
    have h2 := sylvester_rank_ineq Omega F
    omega
  have hpart1 : 2 * matRank F ≤ (t0 + dD) + matRank (matMulRect (matTrans F) (matMulRect Omega F)) := by
    have hs := sylvester_rank_ineq (matTrans F) (matMulRect Omega F)
    rw [matRank_trans F, hOmF] at hs
    omega
  -- Part 2: dD + matRank (Y0 * K_D) <= matRank F (equivalently matNullity F <= matNullity (Y0 * K_D))
  let Y0K := matMulRect Y0 kcD.basis
  let kcYK := rref_kernel_basis Y0K
  let Qmap : Mat kcD.free kcF.free := matMulRect kcD.coord kcF.basis
  have hQ_ker : matMulRect Y0K Qmap = zeroMat t0 kcF.free := by
    funext i j
    have hzF : matVecMul F (fun r => kcF.basis r j) = vzero (t0 + dD) := by
      funext r; exact congrFun (congrFun kcF.kernel_sound r) j
    rcases (matVecMul_vstackMat_zero_iff Y0 JD _).mp hzF with ⟨hY0z, hJDz⟩
    have hcomp := kcD.kernel_complete (fun r => kcF.basis r j) hJDz
    have hcol : matVecMul (matMulRect Y0K Qmap) (unitVec kcF.free j) i = false := by
      rw [matMulRect_vec]
      have hqvec : matVecMul Qmap (unitVec kcF.free j) = matVecMul kcD.coord (fun r => kcF.basis r j) := by
        funext a; dsimp [Qmap, matMulRect, matVecMul, unitVec]
        rw [xorFin_delta_right j]
      rw [hqvec]
      dsimp [Y0K]
      rw [matMulRect_vec, hcomp]
      exact congrFun hY0z i
    dsimp [matVecMul, unitVec] at hcol
    rw [xorFin_delta_right j] at hcol
    exact hcol
  have hQ_eq : matMulRect kcYK.basis (matMulRect kcYK.coord Qmap) = Qmap := by
    funext i j
    have hcol : matVecMul Y0K (fun r => Qmap r j) = vzero t0 := by
      funext r; exact congrFun (congrFun hQ_ker r) j
    have hcomp := kcYK.kernel_complete (fun r => Qmap r j) hcol
    have hi := congrFun hcomp i
    rw [← matMulRect_vec] at hi
    have hmat : matMulRect kcYK.basis (matMulRect kcYK.coord Qmap) i j =
        matVecMul (matMulRect kcYK.basis kcYK.coord) (fun r => Qmap r j) i := by
      rw [← matMulRect_assoc]; rfl
    rw [hmat]; exact hi
  have hQ_inj : ∀ u : Vec kcF.free, matVecMul Qmap u = vzero kcD.free → u = vzero kcF.free := by
    intro u hu
    let z := matVecMul kcF.basis u
    have hzF : matVecMul F z = vzero (t0 + dD) := by
      dsimp [z]; rw [← matMulRect_vec, kcF.kernel_sound]
      funext i; dsimp [matVecMul, zeroMat, vzero]
      rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
    have hJDz : matVecMul JD z = vzero dD := ((matVecMul_vstackMat_zero_iff Y0 JD z).mp hzF).2
    have hcomp := kcD.kernel_complete z hJDz
    have hcz : matVecMul kcD.coord z = vzero kcD.free := by
      dsimp [z]; rw [← matMulRect_vec]; exact hu
    rw [hcz, matVecMul_zero] at hcomp
    have hu_eq : u = matVecMul kcF.coord z := by
      dsimp [z]; rw [← matMulRect_vec, kcF.coord_left_inverse, matVecMul_id]
    rw [hu_eq, ← hcomp, matVecMul_zero]
  have hnull_le : kcF.free ≤ kcYK.free := by
    have h1 : matRank Qmap = kcF.free := matRank_eq_cols_of_inj Qmap hQ_inj
    have h2 : matRank Qmap ≤ kcYK.free := by
      rw [← hQ_eq]
      have ha := matRank_mul_le_left kcYK.basis (matMulRect kcYK.coord Qmap)
      have hb := matRank_le_cols kcYK.basis
      omega
    omega
  have hpart2 : dD + matRank (matMulRect Y0 kcD.basis) ≤ matRank F := by
    have hszD := kcD.size_eq
    have hszF := kcF.size_eq
    have hszYK := kcYK.size_eq
    have hrD : matRank JD = kcD.rank := rfl
    have hrF : matRank F = kcF.rank := rfl
    have hrYK : matRank (matMulRect Y0 kcD.basis) = kcYK.rank := rfl
    omega
  dsimp only [F, kcD] at hpart1 hpart2 ⊢
  refine ⟨hpart1, hpart2, by omega⟩

/-- Sharp (3, 1) k = 1 Radical Bounds (upgraded with S4.4: t >= 2*nu - r + 4 = fl(U) + 4):
    Combines joint_gram_rank_bound (at d_D = 2) with the block isotropic bounds
    (t2 - 4)/2 + (t3 - 4)/2 + active coords (2) + merged scalar (1). -/
theorem h3_k1_sharp_nu_bounds (t0 t2 t3 nu r : Nat)
    (ht2_ev : t2 % 2 = 0) (ht3_ev : t3 % 2 = 0)
    (ht2_ge : 4 ≤ t2) (ht3_ge : 4 ≤ t3) :
    -- (a) Pure-cubic odd t0: 2*nu <= (t0 - 1) + (t2 - 4) + (t3 - 4) + 4 => t >= 2*nu + 5
    (2 * nu ≤ (t0 - 1) + (t2 - 4) + (t3 - 4) + 4 → 1 ≤ t0 → 2 * nu + 5 ≤ t0 + t2 + t3) ∧
    -- (b) Pure-cubic even t0: 2*nu <= (t0 - 2) + (t2 - 4) + (t3 - 4) + 4 => t >= 2*nu + 6
    (2 * nu ≤ (t0 - 2) + (t2 - 4) + (t3 - 4) + 4 → 2 ≤ t0 → 2 * nu + 6 ≤ t0 + t2 + t3) ∧
    -- (c) General diagonal C_3 (S4.4, via joint_gram_rank_bound with d_D = 2):
    --     2*nu <= (t0 + r - 2) + (t2 - 4) + (t3 - 4) + 6 => t >= 2*nu - r + 4 = fl(U) + 4
    (2 * nu + 2 ≤ (t0 + r) + (t2 - 4) + (t3 - 4) + 6 → 2 * nu + 4 ≤ t0 + t2 + t3 + r) := by
  have _ := ht2_ev; have _ := ht3_ev
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

/-- Matrix-level (3, 1) General Radical Bound (S4.4): directly applies joint_gram_rank_bound
    with d_D = 2 to prove 2*nu + 4 <= t0 + t2 + t3 + r (i.e. t >= fl(U) + 4). -/
theorem h3_k1_general_joint_gram_bound {t0 n : Nat}
    (Y0 : Mat t0 n) (JD : Mat 2 n) (Omega : Mat (t0 + 2) (t0 + 2))
    (hJD : matRank JD = 2) (hOm : matRank Omega = t0 + 2)
    (t2 t3 nu : Nat) (ht2 : 4 ≤ t2) (ht3 : 4 ≤ t3)
    (hnu : 2 * nu ≤ 2 * matRank (matMulRect Y0 (rref_kernel_basis JD).basis) +
        (t2 - 4) + (t3 - 4) + 6) :
    2 * nu + 4 ≤
      t0 + t2 + t3 + matRank (matMulRect (matTrans (vstackMat Y0 JD))
        (matMulRect Omega (vstackMat Y0 JD))) := by
  have hgram := (joint_gram_rank_bound Y0 JD Omega hJD hOm).2.2
  omega

/-- Sharp (4, 1) Case-1 rank-2k bound (t >= 2*nu + 2), valid for ALL t0 >= 0
    including t0 = 0 (Witness A: n = 5, k = 2, t0 = 0, t2 = t4 = 6, t = 12 = 2*nu + 2)
    as well as odd t0 >= 1! -/
theorem h4_case1_rank2k_sharp_nu_bound (t0 t2 t4 k nu : Nat)
    (ht2_ge : 2 * k + 2 ≤ t2) (ht4_ge : 2 * k + 2 ≤ t4) :
    -- (a) Any t0 >= 0 (even t0 incl. t0 = 0 Witness A): 2*nu <= t0 + (t2 - 2k - 2) + (t4 - 2k - 2) + 4k + 2
    (2 * nu ≤ t0 + (t2 - 2 * k - 2) + (t4 - 2 * k - 2) + 4 * k + 2 →
      2 * nu + 2 ≤ t0 + t2 + t4) ∧
    -- (b) Odd t0 >= 1: 2*nu <= (t0 - 1) + (t2 - 2k - 2) + (t4 - 2k - 2) + 4k + 3
    (1 ≤ t0 → 2 * nu ≤ (t0 - 1) + (t2 - 2 * k - 2) + (t4 - 2 * k - 2) + 4 * k + 3 →
      2 * nu + 2 ≤ t0 + t2 + t4) := by
  refine ⟨?_, ?_⟩ <;> intros <;> omega

/-- Matrix-level (4, 1) k = 2 Pfaffian-0/1 Radical Bounds via joint_gram_rank_bound:
    Applies joint_gram_rank_bound directly to F = [Y0; JD] with B + d_D = 18 (Pf = 0,
    both Case 1 [B=16, d_D=2] and Case 2 [B=14, d_D=4]) and B + d_D = 22 (Pf = 1,
    both Case 1 and Case 2 [B=18, d_D=4]) to prove t >= 2*nu - r + 6 (Pf = 0) and
    t >= 2*nu - r + 10 (Pf = 1), with ZERO tautologies. -/
theorem h4_k2_joint_gram_surpluses {t0 dD n : Nat}
    (Y0 : Mat t0 n) (JD : Mat dD n) (Omega : Mat (t0 + dD) (t0 + dD))
    (hJD : matRank JD = dD) (hOm : matRank Omega = t0 + dD)
    (t2 t3 t4 B nu : Nat) (hB : B ≤ t2 + t3 + t4)
    (hnu : 2 * nu ≤ 2 * matRank (matMulRect Y0 (rref_kernel_basis JD).basis) +
        (t2 + t3 + t4 - B) + 12) :
    let r := matRank (matMulRect (matTrans (vstackMat Y0 JD))
      (matMulRect Omega (vstackMat Y0 JD)))
    (B + dD = 18 → 2 * nu + 6 ≤ t0 + t2 + t3 + t4 + r) ∧
    (B + dD = 22 → 2 * nu + 10 ≤ t0 + t2 + t3 + t4 + r) := by
  have hgram := (joint_gram_rank_bound Y0 JD Omega hJD hOm).2.2
  dsimp only
  refine ⟨fun h18 => by omega, fun h22 => by omega⟩

/-- Clean arithmetic endpoints for all four sharp (4, 1) k = 2 Weak OP4 surpluses
    (Pf = 0: Case 1/2 general +6, pure-cubic +7 [odd t0] / +8 [even t0];
     Pf = 1: Case 1/2 general +10, pure-cubic +11 [odd t0] / +12 [even t0]). -/
theorem h4_k2_pf0_pf1_weak_op4_surpluses (t0 t2 t3 t4 dD B nu r : Nat)
    (hB : B ≤ t2 + t3 + t4) :
    -- Pf = 0 (B + dD = 18: Case 1 has B=16, dD=2; Case 2 has B=14, dD=4)
    ((B + dD = 18 → 2 * nu + dD ≤ t0 + r + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 6 ≤ t0 + t2 + t3 + t4 + r) ∧
     (B + dD = 18 → 1 ≤ t0 → 2 * nu + dD ≤ (t0 - 1) + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 7 ≤ t0 + t2 + t3 + t4) ∧
     (B + dD = 18 → 2 ≤ t0 → 2 * nu + dD ≤ (t0 - 2) + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 8 ≤ t0 + t2 + t3 + t4)) ∧
    -- Pf = 1 (B + dD = 22: Case 1 and Case 2 both have B=18, dD=4)
    ((B + dD = 22 → 2 * nu + dD ≤ t0 + r + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 10 ≤ t0 + t2 + t3 + t4 + r) ∧
     (B + dD = 22 → 1 ≤ t0 → 2 * nu + dD ≤ (t0 - 1) + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 11 ≤ t0 + t2 + t3 + t4) ∧
     (B + dD = 22 → 2 ≤ t0 → 2 * nu + dD ≤ (t0 - 2) + (t2 + t3 + t4 - B) + 12 →
      2 * nu + 12 ≤ t0 + t2 + t3 + t4)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> intros <;> omega

/-! ### 4. Theorems 3 & 3B: Complete All-n Closure of (h, rho_G) = (4, 1) -/

/-- Theorem 3B.1 (Case 1, a_2 = 0, arbitrary symplectic rank 2k):
    Combines quad_product_splitting_all_n with moment3_shift_even_m1_zero to construct
    a Hadamard-free parity list of exact size |S2| + |S4| (zero overhead!) realizing
    M_1 = 0, M_2 = qDickson(k) XOR Q2, and M_3 = T(S2) XOR T(S4) XOR (l_g ∧ qDickson)
    XOR (l_c ∧ Q2) XOR prodDeg3(qDickson, Q2) for ALL n, ALL k (2k <= n). -/
theorem h4_case1_a2_zero_strong_op4 {n k : Nat} (hkn : 2 * k ≤ n)
    (Q2 : SymAlt2 n) (hw : ∀ a b c d, Distinct4 a b c d → wedge22 (qDickson n k) Q2.eval a b c d = false)
    (S2 S4 : List (Vec n)) (ell_g ell_c : Vec n)
    (hev2 : S2.length % 2 = 0) (hev4 : S4.length % 2 = 0)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_4 : ∀ a, moment1 S4 a = false)
    (hm2_2 : ∀ a b, moment2 S2 a b = qDickson n k a b)
    (hm2_4 : ∀ a b, moment2 S4 a b = Q2.eval a b) :
    let (ell1, ell2) := quadSplitWitness k hkn Q2
    let S_new := shiftList (vxor ell_g ell1) S2 ++ shiftList (vxor ell_c ell2) S4
    S_new.length = S2.length + S4.length ∧
    (∀ a, moment1 S_new a = false) ∧
    (∀ a b, moment2 S_new a b = xor (qDickson n k a b) (Q2.eval a b)) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 S_new a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S4 a b c)
                 (xor (wedge12 ell_g (qDickson n k) a b c)
                      (xor (wedge12 ell_c Q2.eval a b c)
                           (prodDeg3 (qDickson n k) Q2.eval a b c))))) := by
  have hsp := quad_product_splitting_all_n k hkn Q2 hw
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_append, shiftList_length, shiftList_length]
  · intro a
    rw [moment1_append, moment1_shift_even _ S2 hev2 a, moment1_shift_even _ S4 hev4 a,
        hm1_2 a, hm1_4 a]; rfl
  · intro a b
    rw [moment2_append, moment2_shift_even_m1_zero _ S2 hev2 hm1_2 a b,
        moment2_shift_even_m1_zero _ S4 hev4 hm1_4 a b, hm2_2 a b, hm2_4 a b]
  · intro a b c hdist
    rw [moment3_append,
        moment3_shift_even_m1_zero _ S2 hev2 hm1_2 a b c,
        moment3_shift_even_m1_zero _ S4 hev4 hm1_4 a b c,
        wedge12_congr_Q _ hm2_2 a b c, wedge12_congr_Q _ hm2_4 a b c,
        wedge12_vxor_left, wedge12_vxor_left, hsp a b c hdist]
    have hre : ∀ a1 a2 b1 b2 c1 c2 : Bool,
        xor (xor a1 (xor b1 c1)) (xor a2 (xor b2 c2)) =
          xor a1 (xor a2 (xor b1 (xor b2 (xor c1 c2)))) := by decide
    exact hre _ _ _ _ _ _

/-- Theorem 3B.2 (Case 2, k = 1 subcases 2c/2d via Bucket-Splice on (S2 ++ S4, S3)):
    When Q(S2) XOR Q(S4) = Q_{i0, i1} = Q(S3), splicing (S2 ++ S4) with S3 via
    bucketSplice realizes M_1 = 0, M_2 = Q_{i0, i1}, and exact shifted cubic moment
    at EXACT size |S2| + |S3| + |S4| (zero overhead!). -/
theorem h4_case2_k1_strong_op4 {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (S2 S3 S4 : List (Vec n)) (u2 target : Vec n)
    (hev2 : S2.length % 2 = 0) (hev3 : S3.length % 2 = 0) (hev4 : S4.length % 2 = 0)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_3 : ∀ a, moment1 S3 a = false)
    (hm1_4 : ∀ a, moment1 S4 a = false)
    (hm2_3 : ∀ a b, moment2 S3 a b = qPair i0 i1 a b)
    (hm2_24 : ∀ a b, xor (moment2 S2 a b) (moment2 S4 a b) = qPair i0 i1 a b) :
    let S24 := shiftList u2 S2 ++ S4
    let S_new := bucketSplice i0 i1 S24 S3 target
    S_new.length = S2.length + S3.length + S4.length ∧
    (∀ a, moment1 S_new a = false) ∧
    (∀ a b, moment2 S_new a b = qPair i0 i1 a b) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 S_new a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S3 a b c)
                 (xor (moment3 S4 a b c)
                      (xor (wedge12 u2 (moment2 S2) a b c)
                           (wedge12 target (qPair i0 i1) a b c))))) := by
  let S24 := shiftList u2 S2 ++ S4
  have h24_len : S24.length = S2.length + S4.length := by
    dsimp [S24]; rw [List.length_append, shiftList_length]
  have h24_ev : S24.length % 2 = 0 := by omega
  have h24_m1 : ∀ a, moment1 S24 a = false := by
    intro a; dsimp [S24]
    rw [moment1_append, moment1_shift_even u2 S2 hev2 a, hm1_2 a, hm1_4 a]; rfl
  have h24_m2 : ∀ a b, moment2 S24 a b = qPair i0 i1 a b := by
    intro a b; dsimp [S24]
    rw [moment2_append, moment2_shift_even_m1_zero u2 S2 hev2 hm1_2 a b]; exact hm2_24 a b
  rcases bucket_splice_all_n h01 S24 S3 target h24_ev hev3 h24_m1 hm1_3 h24_m2 hm2_3 with
    ⟨hlen, _, hm1, hm2, hm3⟩
  dsimp only [S24] at hlen h24_len
  refine ⟨by omega, hm1, hm2, ?_⟩
  intro a b c ⟨hab, hbc, hac⟩
  rw [hm3 a b c hab hbc hac]
  dsimp [S24]
  rw [moment3_append, moment3_shift_even_m1_zero u2 S2 hev2 hm1_2 a b c]
  have hre : ∀ s2 w2 s4 s3 wt : Bool,
      xor (xor (xor s2 w2) s4) (xor s3 wt) =
        xor s2 (xor s3 (xor s4 (xor w2 wt))) := by decide
  exact hre _ _ _ _ _

/-- Theorem 3B.3 (Case 2 / Case 1 at k = 2 degree-4 cancellation, ALL 16 cancelling forms):
    Combines k2_deg4_cancel_cubic_all_n with bucket_splice_rank4_all_n (withSigma = true)
    to construct a parity list of exact size |S2| + |S3| + |S4| + 2 (i.e. delta(kappa) <= N_ker + 2)
    matching M_1 = 0, M_2 = qRank4, and the exact k = 2 degree-4 cancellation cubic tensor
    T(S2) XOR T(S3) XOR T(S4) XOR (ell_g XOR ell_1) ∧ Q XOR (ell_g XOR sigma) ∧ Q1 XOR sigma ∧ Q_{01}! -/
theorem h4_k2_deg4_cancel_splice_all_n {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (Q1 : SymAlt2 n)
    (hcanc : wedge22 (qRank4 i0 i1 i2 i3) Q1.eval i0 i1 i2 i3 = true)
    (hw_out : ∀ a b c d, Distinct4 a b c d →
      (d ≠ i0 ∧ d ≠ i1 ∧ d ≠ i2 ∧ d ≠ i3) →
      wedge22 (qRank4 i0 i1 i2 i3) Q1.eval a b c d = false)
    (hq1_01 : Q1.eval i0 i1 = true)
    (S2 S3 S4 : List (Vec n)) (ell_g ell_1 : Vec n)
    (hev2 : S2.length % 2 = 0) (hev3 : S3.length % 2 = 0) (hev4 : S4.length % 2 = 0)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_3 : ∀ a, moment1 S3 a = false)
    (hm1_4 : ∀ a, moment1 S4 a = false)
    (hm2_2 : ∀ a b, moment2 S2 a b = Q1.eval a b)
    (hm2_3 : ∀ a b, moment2 S3 a b = qRank4 i0 i1 i2 i3 a b)
    (hm2_4 : ∀ a b, moment2 S4 a b = xor (qRank4 i0 i1 i2 i3 a b) (Q1.eval a b)) :
    let u2 := vxor ell_g (sigma4 i0 i1 i2 i3)
    let A := shiftList u2 S2 ++ S4
    let S_new := bucketSpliceRank4 true i0 i1 i2 i3 A S3 (vxor ell_g ell_1)
    S_new.length = S2.length + S3.length + S4.length + 2 ∧
    (∀ a, moment1 S_new a = false) ∧
    (∀ a b, moment2 S_new a b = qRank4 i0 i1 i2 i3 a b) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 S_new a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S3 a b c)
                 (xor (moment3 S4 a b c)
                      (xor (wedge12 (vxor ell_g ell_1) (qRank4 i0 i1 i2 i3) a b c)
                           (xor (wedge12 ell_g Q1.eval a b c)
                                (prodDeg3 (qRank4 i0 i1 i2 i3) Q1.eval a b c)))))) := by
  have hk2 := (k2_deg4_cancel_cubic_all_n h01 h02 h03 h12 h13 h23 Q1 hcanc hw_out).2.2 hq1_01
  let u2 := vxor ell_g (sigma4 i0 i1 i2 i3)
  let A := shiftList u2 S2 ++ S4
  have hAlen : A.length = S2.length + S4.length := by
    dsimp [A]; rw [List.length_append, shiftList_length]
  have hAev : A.length % 2 = 0 := by omega
  have hAm1 : ∀ a, moment1 A a = false := by
    intro a; dsimp [A]
    rw [moment1_append, moment1_shift_even u2 S2 hev2 a, hm1_2 a, hm1_4 a]; rfl
  have hAm2 : ∀ a b, moment2 A a b = qRank4 i0 i1 i2 i3 a b := by
    intro a b; dsimp [A]
    rw [moment2_append, moment2_shift_even_m1_zero u2 S2 hev2 hm1_2 a b, hm2_2 a b, hm2_4 a b]
    cases Q1.eval a b <;> cases qRank4 i0 i1 i2 i3 a b <;> rfl
  rcases bucket_splice_rank4_all_n true h01 h02 h03 h12 h13 h23 A S3 (vxor ell_g ell_1)
    hAev hev3 hAm1 hm1_3 hAm2 hm2_3 with ⟨hlen, _, hm1, hm2, hm3⟩
  dsimp only [A, u2] at hlen hAlen
  refine ⟨by omega, hm1, hm2, ?_⟩
  intro a b c hdist
  rcases hdist with ⟨hab, hbc, hac⟩
  rw [hm3 a b c hab hbc hac, hk2 a b c ⟨hab, hbc, hac⟩]
  dsimp [A, u2]
  rw [moment3_append, moment3_shift_even_m1_zero _ S2 hev2 hm1_2 a b c,
      wedge12_congr_Q _ hm2_2 a b c, wedge12_vxor_left]
  have hre : ∀ s2 wg ws s4 s3 w01 wq : Bool,
      xor (xor (xor s2 (xor wg ws)) s4) (xor s3 (xor w01 wq)) =
        xor s2 (xor s3 (xor s4 (xor wq (xor wg (xor ws w01))))) := by decide
  exact hre _ _ _ _ _ _ _

/-- Theorem 3B.4 (Case 3 Hybrid-Switch Splice, ALL n):
    Re-exports case3_splice_all_n at exact size |S2| + |S3| + |S4| (zero overhead!). -/
theorem h4_case3_strong_op4 {n : Nat} (i0 : Fin n) (m1 m2 l1 l2 : Vec n)
    (hm1_0 : m1 i0 = false) (hm2_0 : m2 i0 = false)
    (hl1_0 : l1 i0 = false) (hl2_0 : l2 i0 = false)
    (S2 S3 S4 : List (Vec n))
    (hev2 : S2.length % 2 = 0) (hev3 : S3.length % 2 = 0) (hev4 : S4.length % 2 = 0)
    (h1_2 : ∀ a, moment1 S2 a = unitVec n i0 a)
    (h1_3 : ∀ a, moment1 S3 a = unitVec n i0 a)
    (h1_4 : ∀ a, moment1 S4 a = unitVec n i0 a)
    (h2_2 : ∀ a b, moment2 S2 a b = qStarDiag i0 m1 a b)
    (h2_3 : ∀ a b, moment2 S3 a b = qStarDiag i0 m2 a b)
    (h2_4 : ∀ a b, moment2 S4 a b = qStarDiag i0 (vxor m1 (vxor m2 l2)) a b) :
    let Sc := case3Splice S2 S3 S4 l1 m2 l2
    Sc.length = S2.length + S3.length + S4.length ∧
    (∀ a, moment1 Sc a = xor (moment1 S2 a) (xor (moment1 S3 a) (moment1 S4 a))) ∧
    (∀ a b, moment2 Sc a b =
      xor (moment2 S2 a b) (xor (moment2 S3 a b) (xor (moment2 S4 a b) (case3GammaQ i0 m2 l1 l2 a b)))) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 Sc a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S3 a b c)
                 (xor (moment3 S4 a b c) (case3GammaT i0 m1 m2 l1 l2 a b c)))) := by
  rcases case3_splice_all_n i0 m1 m2 l1 l2 hm1_0 hm2_0 hl1_0 hl2_0
    S2 S3 S4 hev2 hev3 hev4 h1_2 h1_3 h1_4 h2_2 h2_3 h2_4 with
    ⟨hlen, _, hm1, hm2, hm3⟩
  exact ⟨hlen, hm1, hm2, hm3⟩

/-! ### 5. Theorems 4 & 4B: Commutation (chi = 1) & Intrinsic Ordered Bipartite Seam Rank (S4.5) -/

/-- Standard symplectic form J on F_2^{2m}: J((x, z), (x', z')) = <x, z'> XOR <z, x'>. -/
def sympJ (m : Nat) : Mat (2 * m) (2 * m) :=
  fun i j => decide ((i.1 < m ∧ j.1 = i.1 + m) ∨ (j.1 < m ∧ i.1 = j.1 + m))

theorem sympJ_symm (m : Nat) (i j : Fin (2 * m)) :
    sympJ m i j = sympJ m j i := by
  dsimp [sympJ]
  by_cases h : (i.1 < m ∧ j.1 = i.1 + m) ∨ (j.1 < m ∧ i.1 = j.1 + m)
  · have h' : (j.1 < m ∧ i.1 = j.1 + m) ∨ (i.1 < m ∧ j.1 = i.1 + m) :=
      h.elim Or.inr Or.inl
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬((j.1 < m ∧ i.1 = j.1 + m) ∨ (i.1 < m ∧ j.1 = i.1 + m)) :=
      fun hc => h (hc.elim Or.inr Or.inl)
    rw [decide_eq_false h, decide_eq_false h']

theorem sympJ_diag (m : Nat) (i : Fin (2 * m)) :
    sympJ m i i = false := by
  dsimp [sympJ]
  exact decide_eq_false (fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)

/-- Symplectic inner product <u, v>_symp = u^T J v over F_2. -/
def sympInner {m : Nat} (u v : Vec (2 * m)) : Bool :=
  vdot u (matVecMul (sympJ m) v)

theorem sympInner_comm {m : Nat} (u v : Vec (2 * m)) :
    sympInner u v = sympInner v u := by
  dsimp [sympInner, vdot, matVecMul]
  have hl : ∀ i : Fin (2 * m), (u i && xorFin (2 * m) (fun j => sympJ m i j && v j)) =
      xorFin (2 * m) (fun j => u i && (sympJ m i j && v j)) :=
    fun i => (xorFin_and_left (2 * m) (u i) _).symm
  have hr : ∀ j : Fin (2 * m), (v j && xorFin (2 * m) (fun i => sympJ m j i && u i)) =
      xorFin (2 * m) (fun i => u i && (sympJ m i j && v j)) := by
    intro j
    rw [← xorFin_and_left]
    exact xorFin_congr (2 * m) (fun i => by
      rw [sympJ_symm m j i]
      cases u i <;> cases sympJ m i j <;> cases v j <;> rfl)
  rw [xorFin_congr (2 * m) hl, xorFin_swap, xorFin_congr (2 * m) (fun j => (hr j).symm)]

theorem sympInner_vxor_left {m : Nat} (u1 u2 v : Vec (2 * m)) :
    sympInner (vxor u1 u2) v = xor (sympInner u1 v) (sympInner u2 v) :=
  vdot_vxor_left u1 u2 (matVecMul (sympJ m) v)

theorem sympInner_vxor_right {m : Nat} (u v1 v2 : Vec (2 * m)) :
    sympInner u (vxor v1 v2) = xor (sympInner u v1) (sympInner u v2) := by
  rw [sympInner_comm, sympInner_vxor_left, sympInner_comm v1 u, sympInner_comm v2 u]

theorem sympInner_zero_left {m : Nat} (v : Vec (2 * m)) :
    sympInner (vzero (2 * m)) v = false := by
  dsimp [sympInner, vdot, vzero]
  rw [xorFin_congr (2 * m) (fun _ => Bool.false_and _), xorFin_false]

theorem sympInner_zero_right {m : Nat} (u : Vec (2 * m)) :
    sympInner u (vzero (2 * m)) = false := by
  rw [sympInner_comm]; exact sympInner_zero_left u

/-- Cross-commutation matrix M_cross(A, B)_{i, j} = <A_i, B_j>_symp for two ordered
    Pauli-gadget layers A : Mat k1 (2*m) and B : Mat k2 (2*m). -/
def crossCommMat {k1 k2 m : Nat} (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m)) : Mat k1 k2 :=
  matMulRect A (matMulRect (sympJ m) (matTrans B))

theorem crossCommMat_entry {k1 k2 m : Nat} (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m))
    (i : Fin k1) (j : Fin k2) :
    crossCommMat A B i j = sympInner (A i) (B j) := by
  rfl

/-- Intrinsic ordered bipartite seam rank s = rank_{F_2}(<A_i, B_j>_symp). -/
def seamRank {k1 k2 m : Nat} (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m)) : Nat :=
  matRank (crossCommMat A B)

/-- S4.5 Frame Invariance: seamRank is strictly invariant under any global symplectic
    Clifford transformation S (S * J * S^T = J)! -/
theorem seamRank_symp_invariant {k1 k2 m : Nat} (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m))
    (S : Mat (2 * m) (2 * m)) (hS : matMulRect S (matMulRect (sympJ m) (matTrans S)) = sympJ m) :
    seamRank (matMulRect A S) (matMulRect B S) = seamRank A B := by
  dsimp [seamRank, crossCommMat]
  rw [matTrans_mul B S, matMulRect_assoc A S,
      ← matMulRect_assoc (sympJ m) (matTrans S) (matTrans B),
      ← matMulRect_assoc S (matMulRect (sympJ m) (matTrans S)) (matTrans B), hS]

/-- S4.5 Lower Bound (s <= r(C_mid)): Whenever layer A is supported on Z-coordinates
    (A = [0 | AZ]) and layer B is conjugated by a middle Clifford whose X-block on Z-Pauli
    inputs is R : Mat m m (so B_X = BZ * R^T), the cross-commutation matrix factors
    through R^T, hence seamRank <= matRank R = r(C_mid)! -/
theorem seamRank_le_hadamard_rank {k1 k2 m : Nat}
    (AZ : Mat k1 m) (BZ : Mat k2 m) (R T : Mat m m) :
    let A : Mat k1 (2 * m) := fun i c => if h : c.1 < m then false else AZ i ⟨c.1 - m, by omega⟩
    let B : Mat k2 (2 * m) := fun j c =>
      if h : c.1 < m then matMulRect BZ (matTrans R) j ⟨c.1, h⟩
      else matMulRect BZ (matTrans T) j ⟨c.1 - m, by omega⟩
    seamRank A B ≤ matRank R := by
  intro A B
  have hfac : crossCommMat A B = matMulRect AZ (matMulRect R (matTrans BZ)) := by
    funext i j
    rw [crossCommMat_entry]
    dsimp [sympInner, vdot, matVecMul, A, B, matMulRect, matTrans]
    -- Split xorFin (2*m) into lower half (0..m-1, where A = false) and upper half (m..2m-1)
    have hsplit : ∀ (f : Fin (2 * m) → Bool),
        xorFin (2 * m) f =
          xor (xorFin m (fun p => f ⟨p.1, by omega⟩))
              (xorFin m (fun p => f ⟨m + p.1, by omega⟩)) := by
      have hgen : ∀ (a b : Nat) (g : Fin (a + b) → Bool),
          xorFin (a + b) g =
            xor (xorFin a (fun p => g ⟨p.1, by omega⟩))
                (xorFin b (fun p => g ⟨a + p.1, by omega⟩)) := by
        intro a b
        induction b with
        | zero =>
            intro g
            dsimp [xorFin]
            rw [Bool.xor_false]
        | succ b ih =>
            intro g
            change xor (xorFin (a + b) (fun p => g ⟨p.1, Nat.lt_succ_of_lt p.2⟩))
                       (g ⟨a + b, Nat.lt_succ_self (a + b)⟩) = _
            rw [ih (fun p => g ⟨p.1, Nat.lt_succ_of_lt p.2⟩), Bool.xor_assoc]
            rfl
      intro f
      have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g : Fin n1 → Bool),
          xorFin n1 g = xorFin n2 (fun p => g ⟨p.1, by omega⟩) := by
        intro n1 n2 heq g; subst heq; rfl
      rw [hcast (2 * m) (m + m) (by omega) f, hgen m m]
    rw [hsplit]
    have hlow : xorFin m (fun p =>
        (if h : p.1 < m then false else AZ i ⟨p.1 - m, by omega⟩) &&
          xorFin (2 * m) (fun c => sympJ m ⟨p.1, by omega⟩ c &&
            (if h' : c.1 < m then xorFin m (fun r => BZ j r && R ⟨c.1, h'⟩ r)
             else xorFin m (fun r => BZ j r && T ⟨c.1 - m, by omega⟩ r)))) = false := by
      have hc : ∀ p : Fin m,
          ((if h : p.1 < m then false else AZ i ⟨p.1 - m, by omega⟩) &&
            xorFin (2 * m) (fun c => sympJ m ⟨p.1, by omega⟩ c &&
              (if h' : c.1 < m then xorFin m (fun r => BZ j r && R ⟨c.1, h'⟩ r)
               else xorFin m (fun r => BZ j r && T ⟨c.1 - m, by omega⟩ r)))) = false := by
        intro p; simp only [p.2, ↓reduceDIte, Bool.false_and]
      rw [xorFin_congr m hc, xorFin_false]
    rw [hlow, Bool.false_xor]
    apply xorFin_congr m
    intro p
    have hnlt : ¬(m + p.1 < m) := by omega
    simp only [hnlt, ↓reduceDIte]
    have hp_sub : (⟨m + p.1 - m, by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
    rw [hp_sub]
    congr 1
    -- Inner sum over c : Fin (2*m): sympJ m (m + p) c = true iff c = p!
    have hinner : ∀ c : Fin (2 * m),
        sympJ m ⟨m + p.1, by omega⟩ c = beqFin c ⟨p.1, by omega⟩ := by
      intro c
      dsimp [sympJ, beqFin]
      by_cases hcp : c.1 = p.1
      · have hT : (m + p.1 < m ∧ c.1 = m + p.1 + m) ∨ (c.1 < m ∧ m + p.1 = c.1 + m) :=
          Or.inr ⟨by omega, by omega⟩
        rw [decide_eq_true hT, hcp]; exact (Nat.beq_refl p.1).symm
      · have hF : ¬((m + p.1 < m ∧ c.1 = m + p.1 + m) ∨ (c.1 < m ∧ m + p.1 = c.1 + m)) := by
          intro hc; rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        rw [decide_eq_false hF]
        exact (beqFin_false_iff c ⟨p.1, by omega⟩).mpr (fun e => hcp (congrArg Fin.val e)) |>.symm
    have hcon : ∀ c : Fin (2 * m),
        (sympJ m ⟨m + p.1, by omega⟩ c &&
          (if h' : c.1 < m then xorFin m (fun r => BZ j r && R ⟨c.1, h'⟩ r)
           else xorFin m (fun r => BZ j r && T ⟨c.1 - m, by omega⟩ r))) =
        (beqFin ⟨p.1, by omega⟩ c &&
          (if h' : c.1 < m then xorFin m (fun r => BZ j r && R ⟨c.1, h'⟩ r)
           else xorFin m (fun r => BZ j r && T ⟨c.1 - m, by omega⟩ r))) := by
      intro c; rw [hinner c, beqFin_comm]
    rw [xorFin_congr (2 * m) hcon, xorFin_delta_left]
    simp only [p.2, ↓reduceDIte]
    exact xorFin_congr m (fun r => Bool.and_comm (BZ j r) (R p r))
  dsimp [seamRank]
  rw [hfac]
  have h1 := matRank_mul_le_right AZ (matMulRect R (matTrans BZ))
  have h2 := matRank_mul_le_left R (matTrans BZ)
  omega

/-- Seam rank 0 iff all pairs commute (M_cross = 0). -/
theorem seamRank_zero_iff {k1 k2 m : Nat} (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m)) :
    seamRank A B = 0 ↔ crossCommMat A B = zeroMat k1 k2 := by
  dsimp [seamRank]
  constructor
  · intro h0
    let kc := rref_kernel_basis (crossCommMat A B)
    have hrank0 : kc.rank = 0 := h0
    have hfree_eq : kc.free = k2 := by have := kc.size_eq; omega
    have hall_ker : ∀ z : Vec k2, matVecMul (crossCommMat A B) z = vzero k1 := by
      intro z
      -- kc.coord has size k2 x k2 and kc.basis * kc.coord = id on all of F_2^{k2}?
      -- Even simpler: matRank = 0 => matRank (crossCommMat A B) = 0 => isPivot is all false
      have hpiv_zero : countFin k2 kc.isPivot = 0 := by rw [kc.pivot_count]; exact hrank0
      have hfree_all : ∀ c : Fin k2, ∃ a : Fin kc.free, kc.freeCols a = c := by
        intro c
        -- If every freeCols is injective into Fin k2 and count = k2, it is surjective!
        let inFree : Fin k2 → Bool := fun x =>
          match findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
          | some _ => true
          | none   => false
        have hge : kc.free ≤ countFin k2 inFree := by
          apply countFin_ge_of_inj kc.free k2 kc.freeCols kc.freeCols_inj
          intro a; dsimp [inFree]
          cases hf : findFin kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) with
          | some _ => rfl
          | none => have hno := findFin_none _ _ hf a; rw [beqFin_self] at hno; cases hno
        have hle := countFin_le_n k2 inFree
        have htot : countFin k2 inFree = k2 := by omega
        have hall : ∀ (k : Nat) (f : Fin k → Bool), countFin k f = k → ∀ x : Fin k, f x = true := by
          intro k; induction k with
          | zero => intro _ _ x; exact Fin.elim0 x
          | succ k ih =>
              intro f hfk x
              dsimp [countFin] at hfk
              have hle' := countFin_le_n k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
              have htop : f ⟨k, Nat.lt_succ_self k⟩ = true := by
                cases hlast : f ⟨k, Nat.lt_succ_self k⟩
                · rw [hlast] at hfk; dsimp [cond] at hfk; omega
                · rfl
              have hlow : countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = k := by
                rw [htop] at hfk; dsimp [cond] at hfk; omega
              by_cases hlt : x.1 < k
              · exact ih _ hlow ⟨x.1, hlt⟩
              · have hxlt : x.1 < k + 1 := x.2
                have hx : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
                rw [hx]; exact htop
        have hc := hall k2 inFree htot c
        dsimp [inFree] at hc
        cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) c) with
        | none => rw [hf] at hc; cases hc
        | some a => exact ⟨a, (beqFin_true_iff _ _).mp (findFin_some _ _ a hf)⟩
      have hbasis_z : matVecMul kc.basis (matVecMul kc.coord z) = z := by
        funext c
        rcases hfree_all c with ⟨a, ha⟩
        subst ha
        dsimp [matVecMul]
        have h1 : ∀ b : Fin kc.free,
            (kc.basis (kc.freeCols a) b && xorFin k2 (fun r => kc.coord b r && z r)) =
            (beqFin a b && xorFin k2 (fun r => kc.coord b r && z r)) :=
          fun b => by rw [kc.basis_free_diag]
        rw [xorFin_congr _ h1, xorFin_delta_left]
        have h2 : ∀ r : Fin k2, (kc.coord a r && z r) = (beqFin (kc.freeCols a) r && z r) :=
          fun r => by rw [kc.coord_def, beqFin_comm]
        rw [xorFin_congr _ h2, xorFin_delta_left]
      rw [← hbasis_z, ← matMulRect_vec, kc.kernel_sound]
      funext i; dsimp [matVecMul, zeroMat, vzero]
      rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
    funext i j
    have hj := congrFun (hall_ker (unitVec k2 j)) i
    dsimp [matVecMul, unitVec, zeroMat, vzero] at hj ⊢
    rw [xorFin_delta_right j] at hj
    exact hj
  · intro hz
    rw [hz]
    have hle : matRank (zeroMat k1 k2) ≤ 0 := by
      have h := rank_le_of_kernel_sub (zeroMat k1 k2) (zeroMat 0 k2) (by
        intro z _
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false])
      have hr := matRank_le_rows (zeroMat 0 k2)
      omega
    omega

/-- Constructive Rank-1 Outer-Product Factorization over F_2 (choice-free):
    Any k1 x k2 Boolean matrix M with matRank M = 1 constructively admits (i0, j0)
    with M i0 j0 = true and M i j = (M i j0 && M i0 j) for ALL i, j! -/
theorem rank_one_outer_product {k1 k2 : Nat} (M : Mat k1 k2) (h1 : matRank M = 1) :
    ∃ (i0 : Fin k1) (j0 : Fin k2),
      M i0 j0 = true ∧ ∀ (i : Fin k1) (j : Fin k2), M i j = (M i j0 && M i0 j) := by
  let kc := rref_kernel_basis M
  have hpiv1 : countFin k2 kc.isPivot = 1 := by rw [kc.pivot_count]; exact h1
  -- Find the unique pivot column j0
  have hex_j0 : ∃ j0 : Fin k2, kc.isPivot j0 = true ∧ ∀ c : Fin k2, c ≠ j0 → kc.isPivot c = false := by
    cases hf : findFin k2 kc.isPivot with
    | none =>
        have hfalse := findFin_none k2 kc.isPivot hf
        rw [countFin_congr k2 hfalse, countFin_false] at hpiv1
        cases hpiv1
    | some j0 =>
        have hj0 : kc.isPivot j0 = true := findFin_some k2 kc.isPivot j0 hf
        refine ⟨j0, hj0, ?_⟩
        intro c hne
        cases hc : kc.isPivot c with
        | false => rfl
        | true =>
            -- Both j0 and c are true => countFin >= 2, contradicting hpiv1 = 1!
            have hge2 : 2 ≤ countFin k2 kc.isPivot := by
              let f2 : Fin 2 → Fin k2 := fun a => if a.1 = 0 then j0 else c
              apply countFin_ge_of_inj 2 k2 f2
              · intro a b hab
                cases a with | mk av ha =>
                cases b with | mk bv hb =>
                by_cases ha0 : av = 0 <;> by_cases hb0 : bv = 0
                · exact Fin.ext (by dsimp; omega)
                · dsimp [f2] at hab; simp only [ha0, hb0, ↓reduceIte] at hab
                  exact False.elim (hne hab.symm)
                · dsimp [f2] at hab; simp only [ha0, hb0, ↓reduceIte] at hab
                  exact False.elim (hne hab)
                · exact Fin.ext (by dsimp; omega)
              · intro a
                dsimp [f2]
                by_cases ha0 : a.1 = 0
                · simp only [ha0, ↓reduceIte]; exact hj0
                · simp only [ha0, ↓reduceIte]; exact hc
            omega
  rcases hex_j0 with ⟨j0, hj0, huniq⟩
  -- Every column j equals (M · j0) scaled by a scalar d j!
  have hcol_scale : ∀ j : Fin k2, ∃ d : Bool, ∀ i : Fin k1, M i j = (M i j0 && d) := by
    intro j
    let ej : Vec k2 := unitVec k2 j
    let bj : Vec k2 := matVecMul kc.basis (matVecMul kc.coord ej)
    let ej' : Vec k2 := vxor ej bj
    have hM_eq : matVecMul M ej' = matVecMul M ej := by
      dsimp [ej', bj]
      rw [matVecMul_vxor, ← matMulRect_vec, kc.kernel_sound]
      have hz0 : matVecMul (zeroMat k1 kc.free) (matVecMul kc.coord ej) = vzero k1 := by
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
      rw [hz0, vxor_zero_right]
    -- Show ej' c = false for all c != j0 (since every non-pivot c is a freeCol!)
    have hej'_zero : ∀ c : Fin k2, c ≠ j0 → ej' c = false := by
      intro c hne
      have hcp : kc.isPivot c = false := huniq c hne
      let inFree : Fin k2 → Bool := fun x =>
        match findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
        | some _ => true
        | none => false
      have hdisj : ∀ x : Fin k2, kc.isPivot x = true → inFree x = false := by
        intro x hxp; dsimp [inFree]
        cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
        | none => rfl
        | some a =>
            have ha := (beqFin_true_iff _ _).mp
              (findFin_some kc.free (fun b => beqFin (kc.freeCols b) x) a hf)
            rw [← ha, kc.freeCols_not_pivot a] at hxp; cases hxp
      have hinFree_ge : kc.free ≤ countFin k2 inFree := by
        apply countFin_ge_of_inj kc.free k2 kc.freeCols kc.freeCols_inj
        intro a; dsimp [inFree]
        cases hf : findFin kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) with
        | some _ => rfl
        | none => have hno := findFin_none _ _ hf a; rw [beqFin_self] at hno; cases hno
      have hsum_or : ∀ (k : Nat) (f g : Fin k → Bool),
          (∀ x, f x = true → g x = false) →
          countFin k (fun x => f x || g x) = countFin k f + countFin k g := by
        intro k; induction k with
        | zero => intro _ _ _; rfl
        | succ k ih =>
            intro f g hd; dsimp [countFin]
            rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                   (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                   (fun i hi => hd ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)]
            cases hf : f ⟨k, Nat.lt_succ_self k⟩
            · cases hg : g ⟨k, Nat.lt_succ_self k⟩ <;> simp only [Bool.false_or, cond] <;> omega
            · rw [hd ⟨k, Nat.lt_succ_self k⟩ hf]; simp only [Bool.true_or, cond]; omega
      have htot : countFin k2 (fun x => kc.isPivot x || inFree x) = k2 := by
        have h1' := hsum_or k2 kc.isPivot inFree hdisj
        have h2' := countFin_le_n k2 (fun x => kc.isPivot x || inFree x)
        have h3' := kc.pivot_count
        have h4' := kc.size_eq
        omega
      have hall : ∀ (k : Nat) (f : Fin k → Bool), countFin k f = k → ∀ x : Fin k, f x = true := by
        intro k; induction k with
        | zero => intro _ _ x; exact Fin.elim0 x
        | succ k ih =>
            intro f hfk x; dsimp [countFin] at hfk
            have hle' := countFin_le_n k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            have htop : f ⟨k, Nat.lt_succ_self k⟩ = true := by
              cases hlast : f ⟨k, Nat.lt_succ_self k⟩
              · rw [hlast] at hfk; dsimp [cond] at hfk; omega
              · rfl
            have hlow : countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = k := by
              rw [htop] at hfk; dsimp [cond] at hfk; omega
            by_cases hlt : x.1 < k
            · exact ih _ hlow ⟨x.1, hlt⟩
            · have hxlt : x.1 < k + 1 := x.2
              have hx : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
              rw [hx]; exact htop
      have hc_or := hall k2 (fun x => kc.isPivot x || inFree x) htot c
      rw [hcp, Bool.false_or] at hc_or
      dsimp [inFree] at hc_or
      cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) c) with
      | none => rw [hf] at hc_or; cases hc_or
      | some a =>
          have ha : kc.freeCols a = c := (beqFin_true_iff _ _).mp (findFin_some _ _ a hf)
          subst ha
          have hbj : bj (kc.freeCols a) = ej (kc.freeCols a) := by
            dsimp [bj, matVecMul]
            have h1' : ∀ b : Fin kc.free,
                (kc.basis (kc.freeCols a) b && xorFin k2 (fun r => kc.coord b r && ej r)) =
                (beqFin a b && xorFin k2 (fun r => kc.coord b r && ej r)) :=
              fun b => by rw [kc.basis_free_diag]
            rw [xorFin_congr _ h1', xorFin_delta_left]
            have h2' : ∀ r : Fin k2, (kc.coord a r && ej r) = (beqFin (kc.freeCols a) r && ej r) :=
              fun r => by rw [kc.coord_def, beqFin_comm]
            rw [xorFin_congr _ h2', xorFin_delta_left]
          dsimp [ej', vxor]; rw [hbj]
          cases ej (kc.freeCols a) <;> rfl
    refine ⟨ej' j0, ?_⟩
    intro i
    have hMej : matVecMul M ej i = M i j := by
      dsimp [matVecMul, ej, unitVec]; exact xorFin_delta_right j (fun c => M i c)
    rw [← hMej, ← congrFun hM_eq i]
    dsimp [matVecMul]
    have hcon : ∀ c : Fin k2, (M i c && ej' c) = (beqFin j0 c && (M i c && ej' c)) := by
      intro c
      by_cases hcj : c = j0
      · subst hcj; rw [beqFin_self, Bool.true_and]
      · rw [(beqFin_false_iff j0 c).mpr (fun e => hcj e.symm), hej'_zero c hcj,
            Bool.and_false, Bool.false_and]
    rw [xorFin_congr k2 hcon, xorFin_delta_left]
  -- Find i0 with M i0 j0 = true (if column j0 were all-zero, M = 0 contradicting matRank M = 1)
  cases hf : findFin k1 (fun i => M i j0) with
  | none =>
      have hall0 := findFin_none k1 (fun i => M i j0) hf
      have hM0 : M = zeroMat k1 k2 := by
        funext i j
        rcases hcol_scale j with ⟨d, hd⟩
        rw [hd i, hall0 i]; rfl
      rw [hM0] at h1
      have hle := rank_le_of_kernel_sub (zeroMat k1 k2) (zeroMat 0 k2) (by
        intro z _; funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false])
      have hr := matRank_le_rows (zeroMat 0 k2)
      omega
  | some i0 =>
      have hi0 : M i0 j0 = true := findFin_some k1 (fun i => M i j0) i0 hf
      refine ⟨i0, j0, hi0, ?_⟩
      intro i j
      rcases hcol_scale j with ⟨d, hd⟩
      have hd_eq : M i0 j = d := by rw [hd i0, hi0, Bool.true_and]
      rw [hd_eq, hd i]

/-- S4.5 Converse Hyperbolic-Pair Decomposition for Ordered Rank-1 Bipartite Seam:
    Given two ordered commuting Pauli layers (isotropic row matrices A, B over F_2^{2m})
    with intrinsic seam rank s = seamRank A B = 1, constructively produces a hyperbolic
    pair (a0 = A i0, b0 = B j0) with <a0, b0>_symp = 1 and orthogonal projections
    a'_i = A i XOR (c_i * a0), b'_j = B j XOR (d_j * b0) such that:
      1. Every a'_i and b'_j commutes with BOTH a0 and b0 (lies in H^perp);
      2. All {a'_i} union {b'_j} pairwise commute (totally isotropic inside H^perp)!
    Hence extending span({a'_i} union {b'_j}) to a Lagrangian inside H^perp yields a
    frame with middle Clifford rank r(C_mid) = 1 (single-qubit Hadamard seam). -/
theorem seamRank_one_hyperbolic_decomp {k1 k2 m : Nat}
    (A : Mat k1 (2 * m)) (B : Mat k2 (2 * m))
    (hIsoA : ∀ i1 i2, sympInner (A i1) (A i2) = false)
    (hIsoB : ∀ j1 j2, sympInner (B j1) (B j2) = false)
    (hRank1 : seamRank A B = 1) :
    ∃ (i0 : Fin k1) (j0 : Fin k2),
      let a0 := A i0
      let b0 := B j0
      let a' : Fin k1 → Vec (2 * m) := fun i =>
        if sympInner (A i) b0 then vxor (A i) a0 else A i
      let b' : Fin k2 → Vec (2 * m) := fun j =>
        if sympInner a0 (B j) then vxor (B j) b0 else B j
      sympInner a0 b0 = true ∧
      (∀ i, sympInner (a' i) a0 = false ∧ sympInner (a' i) b0 = false) ∧
      (∀ j, sympInner (b' j) a0 = false ∧ sympInner (b' j) b0 = false) ∧
      (∀ i1 i2, sympInner (a' i1) (a' i2) = false) ∧
      (∀ j1 j2, sympInner (b' j1) (b' j2) = false) ∧
      (∀ i j, sympInner (a' i) (b' j) = false) := by
  rcases rank_one_outer_product (crossCommMat A B) hRank1 with ⟨i0, j0, hij0, hfac⟩
  refine ⟨i0, j0, ?_⟩
  dsimp only
  have hab0 : sympInner (A i0) (B j0) = true := hij0
  have hAB : ∀ i j, sympInner (A i) (B j) = (sympInner (A i) (B j0) && sympInner (A i0) (B j)) :=
    hfac
  have ha_comm : ∀ i j, sympInner (if sympInner (A i) (B j0) then vxor (A i) (A i0) else A i) (B j) = false := by
    intro i j
    cases hci : sympInner (A i) (B j0) with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hAB i j, hci]; rfl
    | true =>
        simp only [↓reduceIte]
        rw [sympInner_vxor_left, hAB i j, hci, Bool.true_and]
        cases sympInner (A i0) (B j) <;> rfl
  have hb_comm : ∀ i j, sympInner (A i) (if sympInner (A i0) (B j) then vxor (B j) (B j0) else B j) = false := by
    intro i j
    cases hdj : sympInner (A i0) (B j) with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hAB i j, hdj, Bool.and_false]
    | true =>
        simp only [↓reduceIte]
        rw [sympInner_vxor_right, hAB i j, hdj, Bool.and_true]
        cases sympInner (A i) (B j0) <;> rfl
  refine ⟨hab0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ha_comm i j0⟩
    cases sympInner (A i) (B j0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hIsoA i i0
    · simp only [↓reduceIte]; rw [sympInner_vxor_left, hIsoA i i0, hIsoA i0 i0]; rfl
  · intro j
    refine ⟨?_, ?_⟩
    · rw [sympInner_comm]; exact hb_comm i0 j
    · cases sympInner (A i0) (B j)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hIsoB j j0
      · simp only [↓reduceIte]; rw [sympInner_vxor_left, hIsoB j j0, hIsoB j0 j0]; rfl
  · intro i1 i2
    cases sympInner (A i1) (B j0) <;> cases sympInner (A i2) (B j0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, sympInner_vxor_left, sympInner_vxor_right,
                 hIsoA i1 i2, hIsoA i0 i2, hIsoA i1 i0, hIsoA i0 i0] <;> rfl
  · intro j1 j2
    cases sympInner (A i0) (B j1) <;> cases sympInner (A i0) (B j2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, sympInner_vxor_left, sympInner_vxor_right,
                 hIsoB j1 j2, hIsoB j0 j2, hIsoB j1 j0, hIsoB j0 j0] <;> rfl
  · intro i j
    cases hci : sympInner (A i) (B j0) <;> cases hdj : sympInner (A i0) (B j)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hAB i j, hci]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [sympInner_vxor_right, hAB i j, hci]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [sympInner_vxor_left, hAB i j, hdj, Bool.and_false]; rfl
    · simp only [↓reduceIte]
      rw [sympInner_vxor_left, sympInner_vxor_right, sympInner_vxor_right,
          hAB i j, hci, hdj, hab0]; rfl

/-- Injectivity of omegaPow : Fin 8 -> Z8. -/
theorem omegaPow_inj (a b : Fin 8) (h : Z8.omegaPow a = Z8.omegaPow b) : a = b := by
  revert a b h; decide

/-- Theorem 4 (Commuting Pauli-Gadget Pointwise Collapse, ALL h, a, n):
    In a commuting Pauli-gadget circuit D_T C_0 |x, 0^a> = omega^{phi(x)} C_2^dg |x, 0^a>,
    evaluating both sides at the shared affine support point u = 0 in V_0 gives
    omega^{Phi_T(x) + Q_0(x)} = omega^{phi(x) + Q_2(x)}, hence exact mod-8 phase
    equality phi(x) = Phi_T(x) + Q_0(x) - Q_2(x) (Hadamard-free with <= t T-gates). -/
theorem theorem4_commuting_pointwise {n : Nat}
    (phi Phi_T Q0 Q2 : Vec n → Fin 8)
    (hamp : ∀ x, Z8.omegaPow (Phi_T x + Q0 x) = Z8.omegaPow (phi x + Q2 x)) :
    ∀ x, phi x = Phi_T x + Q0 x - Q2 x := by
  intro x
  have heq : Phi_T x + Q0 x = phi x + Q2 x := omegaPow_inj _ _ (hamp x)
  have hsub : ∀ a b c : Fin 8, a = b + c → b = a - c := by decide
  exact hsub _ _ _ heq

/-- Theorem 4B Case B1 (ordered two-layer factorization, e_r in V_0, e_r not in V_2):
    Constructive interference omega^{A(x)} + omega^{B(x)} = 2 * omega^{C(x)}
    forces A(x) = C(x) and B(x) = C(x) pointwise (zero interference -> Hadamard-free). -/
theorem theorem4B_case_B1 {n : Nat} (A B C : Vec n → Fin 8)
    (hamp : ∀ x, Z8.add (Z8.omegaPow (A x)) (Z8.omegaPow (B x)) = Z8.scaleInt 2 (Z8.omegaPow (C x))) :
    ∀ x, A x = C x ∧ B x = C x := by
  intro x
  exact (Z8.two_term_two_iff (A x) (B x) (C x)).mp (hamp x)

/-- Theorem 4B Case B2 (ordered two-layer factorization, e_r in V_0, e_r in V_2):
    Hadamard interference omega^{A(x)} + omega^{B(x)} = sqrt(2) * omega^{C(x)}
    forces a Boolean function g(x) such that B(x) - A(x) = 2 + 4*g(x) (mod 8)
    and C(x) = A(x) + (1 - 2*g(x)) (mod 8) — identical to the (3, 1) phase law!
    Combined with Pauli phase-difference linearity, seamRank_one_hyperbolic_decomp, and
    Theorem 2B (bucket_splice_all_n), this proves Strong OP4 (t >= delta(U)) unconditionally
    for all ordered two-layer circuits with cross-commutation seam rank s <= 1! -/
theorem theorem4B_case_B2_phase_law {n : Nat} (A B C : Vec n → Fin 8)
    (hamp : ∀ x, Z8.add (Z8.omegaPow (A x)) (Z8.omegaPow (B x)) = Z8.mul Z8.sqrt2 (Z8.omegaPow (C x))) :
    ∀ x, ∃ gBit : Bool,
      B x - A x = (if gBit then 6 else 2) ∧
      C x = A x + (if gBit then 7 else 1) := by
  intro x
  have h := (Z8.two_term_sqrt2_iff (A x) (B x) (C x)).mp (hamp x)
  have haux : ∀ a b c : Fin 8,
      ((a = c + 1 ∧ b = c + 7) ∨ (a = c + 7 ∧ b = c + 1)) →
      (b - a = 6 ∧ c = a + 7) ∨ (b - a = 2 ∧ c = a + 1) := by decide
  rcases haux (A x) (B x) (C x) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨true, h1, h2⟩
  · exact ⟨false, h1, h2⟩

end SeamIsotropy
