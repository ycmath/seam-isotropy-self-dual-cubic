/-
  SeamIsotropy.ParityMoments — List-based parity-set moments M_1, M_2, M_3 over F_2^n,
  pure-cubic representations, exact shift identities, and Theorem 1 (Universal Oddness
  of delta(U_f) and No Delta_OP5 = 1 Gap for all non-Clifford pure-cubic gates).

  Shared core interface for both OP5 and OP4 modules.
  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace

namespace SeamIsotropy

/-! ### 1. Parity-set moments M_1, M_2, M_3 (exact Mazumder Def. 14 / Prop. 44) -/

def oddBool (k : Nat) : Bool := Nat.beq (k % 2) 1

theorem oddBool_zero : oddBool 0 = false := rfl

theorem oddBool_succ (k : Nat) : oddBool (k + 1) = !(oddBool k) := by
  dsimp [oddBool]
  cases hm : k % 2 with
  | zero =>
      have h1 : (k + 1) % 2 = 1 := by omega
      rw [h1]; rfl
  | succ r =>
      have hr : r = 0 := by omega
      subst hr
      have h0 : (k + 1) % 2 = 0 := by omega
      rw [h0]; rfl

theorem oddBool_even {k : Nat} (he : k % 2 = 0) : oddBool k = false := by
  dsimp [oddBool]; rw [he]; rfl

/-- Order-1 moment M_{a}(S) = |{y in S : y_a = 1}| mod 2. -/
def moment1 {n : Nat} : List (Vec n) → Fin n → Bool
  | [],      _ => false
  | y :: ys, a => xor (y a) (moment1 ys a)

/-- Order-2 moment M_{a,b}(S) = |{y in S : y_a = y_b = 1}| mod 2 (note M_{a,a} = M_{a}). -/
def moment2 {n : Nat} : List (Vec n) → Fin n → Fin n → Bool
  | [],      _, _ => false
  | y :: ys, a, b => xor (y a && y b) (moment2 ys a b)

/-- Order-3 moment M_{a,b,c}(S) = |{y in S : y_a = y_b = y_c = 1}| mod 2. -/
def moment3 {n : Nat} : List (Vec n) → Fin n → Fin n → Fin n → Bool
  | [],      _, _, _ => false
  | y :: ys, a, b, c => xor (y a && y b && y c) (moment3 ys a b c)

theorem moment2_diag {n : Nat} (S : List (Vec n)) (a : Fin n) :
    moment2 S a a = moment1 S a := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment2, moment1]
      rw [ih]; cases y a <;> rfl

theorem moment3_diag_12 {n : Nat} (S : List (Vec n)) (a c : Fin n) :
    moment3 S a a c = moment2 S a c := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment3, moment2]
      rw [ih]; cases y a <;> cases y c <;> rfl

theorem moment1_append {n : Nat} (S1 S2 : List (Vec n)) (a : Fin n) :
    moment1 (S1 ++ S2) a = xor (moment1 S1 a) (moment1 S2 a) := by
  induction S1 with
  | nil => exact (Bool.false_xor _).symm
  | cons y ys ih =>
      dsimp [moment1]
      rw [ih, Bool.xor_assoc]

theorem moment2_append {n : Nat} (S1 S2 : List (Vec n)) (a b : Fin n) :
    moment2 (S1 ++ S2) a b = xor (moment2 S1 a b) (moment2 S2 a b) := by
  induction S1 with
  | nil => exact (Bool.false_xor _).symm
  | cons y ys ih =>
      dsimp [moment2]
      rw [ih, Bool.xor_assoc]

theorem moment3_append {n : Nat} (S1 S2 : List (Vec n)) (a b c : Fin n) :
    moment3 (S1 ++ S2) a b c = xor (moment3 S1 a b c) (moment3 S2 a b c) := by
  induction S1 with
  | nil => exact (Bool.false_xor _).symm
  | cons y ys ih =>
      dsimp [moment3]
      rw [ih, Bool.xor_assoc]

/-! ### 2. Alternating Trilinear Forms, Pure-Cubic Representation, and Shifts -/

/-- A pure-cubic gate on n qubits is specified by its alternating trilinear form T. -/
structure Alt3Form (n : Nat) where
  eval : Fin n → Fin n → Fin n → Bool
  sym12 : ∀ a b c, eval a b c = eval b a c
  sym23 : ∀ a b c, eval a b c = eval a c b
  alt12 : ∀ a c, eval a a c = false

/-- A parity list S represents the moments (M1, M2, M3). -/
def RepresentsMoments {n : Nat} (S : List (Vec n))
    (m1 : Fin n → Bool) (m2 : Fin n → Fin n → Bool) (m3 : Fin n → Fin n → Fin n → Bool) : Prop :=
  (∀ a, moment1 S a = m1 a) ∧
  (∀ a b, moment2 S a b = m2 a b) ∧
  (∀ a b c, moment3 S a b c = m3 a b c)

/-- A parity list S is pure-cubic (M1 = 0, M2 = 0). -/
def IsPureCubicList {n : Nat} (S : List (Vec n)) : Prop :=
  (∀ a, moment1 S a = false) ∧ (∀ a b, moment2 S a b = false)

/-- S represents the pure-cubic form T (all order-1 and order-2 moments vanish, order-3 matches T). -/
def RepresentsPureCubic {n : Nat} (S : List (Vec n)) (T : Alt3Form n) : Prop :=
  IsPureCubicList S ∧ ∀ a b c, moment3 S a b c = T.eval a b c

/-- Non-Clifford pure-cubic form: T is not identically zero. -/
def IsNonClifford {n : Nat} (T : Alt3Form n) : Prop :=
  ∃ a b c, T.eval a b c = true

theorem non_clifford_nonempty {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (hnc : IsNonClifford T) : S ≠ [] := by
  intro hnil
  subst hnil
  rcases hnc with ⟨a, b, c, ht⟩
  have h0 := hrep.2 a b c
  dsimp [moment3] at h0
  rw [ht] at h0
  cases h0

/-! ### 3. Exact Affine Shift Identities on Parity Lists -/

def shiftList {n : Nat} (v : Vec n) : List (Vec n) → List (Vec n)
  | []      => []
  | y :: ys => vxor v y :: shiftList v ys

theorem shiftList_length {n : Nat} (v : Vec n) (S : List (Vec n)) :
    (shiftList v S).length = S.length := by
  induction S with
  | nil => rfl
  | cons _ _ ih => dsimp [shiftList]; omega

theorem moment1_shift {n : Nat} (v : Vec n) (S : List (Vec n)) (a : Fin n) :
    moment1 (shiftList v S) a = xor (moment1 S a) (v a && oddBool S.length) := by
  induction S with
  | nil =>
      dsimp [shiftList, moment1]
      rw [oddBool_zero, Bool.and_false, Bool.false_xor]
  | cons y ys ih =>
      dsimp [shiftList, moment1, vxor]
      rw [ih, oddBool_succ]
      cases v a <;> cases y a <;> cases moment1 ys a <;> cases oddBool ys.length <;> rfl

theorem moment2_shift {n : Nat} (v : Vec n) (S : List (Vec n)) (a b : Fin n) :
    moment2 (shiftList v S) a b =
      xor (moment2 S a b)
          (xor (v a && moment1 S b)
               (xor (v b && moment1 S a) (v a && v b && oddBool S.length))) := by
  induction S with
  | nil =>
      dsimp [shiftList, moment2, moment1]
      rw [oddBool_zero]
      simp only [Bool.and_false, Bool.xor_false]
  | cons y ys ih =>
      dsimp [shiftList, moment2, moment1, vxor]
      rw [ih, oddBool_succ]
      cases v a <;> cases v b <;> cases y a <;> cases y b <;>
        cases moment1 ys a <;> cases moment1 ys b <;>
        cases moment2 ys a b <;> cases oddBool ys.length <;> rfl

private theorem bool_xor3_expand (va vb vc ya yb yc : Bool) :
    (xor va ya && xor vb yb && xor vc yc) =
      xor (ya && yb && yc)
          (xor (va && (yb && yc))
               (xor (vb && (ya && yc))
                    (xor (vc && (ya && yb))
                         (xor (va && vb && yc)
                              (xor (va && vc && yb)
                                   (xor (vb && vc && ya) (va && vb && vc))))))) := by
  cases va <;> cases vb <;> cases vc <;> cases ya <;> cases yb <;> cases yc <;> rfl

private theorem bool_xor_and_dist (c x y : Bool) :
    (c && xor x y) = xor (c && x) (c && y) := by
  cases c <;> cases x <;> cases y <;> rfl

private theorem bool_xor_not_and (c p : Bool) :
    (c && !p) = xor c (c && p) := by
  cases c <;> cases p <;> rfl

private theorem bool_xor_pair_combine (a1 a2 b1 b2 : Bool) :
    xor (xor a1 a2) (xor b1 b2) = xor (xor a1 b1) (xor a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem moment3_shift {n : Nat} (v : Vec n) (S : List (Vec n)) (a b c : Fin n) :
    moment3 (shiftList v S) a b c =
      xor (moment3 S a b c)
          (xor (v a && moment2 S b c)
               (xor (v b && moment2 S a c)
                    (xor (v c && moment2 S a b)
                         (xor (v a && v b && moment1 S c)
                              (xor (v a && v c && moment1 S b)
                                   (xor (v b && v c && moment1 S a)
                                        (v a && v b && v c && oddBool S.length))))))) := by
  induction S with
  | nil =>
      dsimp [shiftList, moment3, moment2, moment1]
      rw [oddBool_zero]
      simp only [Bool.and_false, Bool.xor_false]
  | cons y ys ih =>
      dsimp [shiftList, moment3, moment2, moment1, vxor]
      rw [ih, oddBool_succ, bool_xor3_expand]
      simp only [bool_xor_and_dist, bool_xor_not_and]
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      rw [bool_xor_pair_combine]; apply congrArg (xor _)
      exact bool_xor_pair_combine _ _ _ _

theorem shift_preserves_pure_cubic_even {n : Nat} (v : Vec n) (S : List (Vec n))
    (heven : S.length % 2 = 0) (hpc : IsPureCubicList S) :
    (∀ a, moment1 (shiftList v S) a = false) ∧
    (∀ a b, moment2 (shiftList v S) a b = false) ∧
    (∀ a b c, moment3 (shiftList v S) a b c = moment3 S a b c) := by
  have hodd : oddBool S.length = false := oddBool_even heven
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [moment1_shift, hpc.1 a, hodd, Bool.and_false, Bool.false_xor]
  · intro a b
    rw [moment2_shift, hpc.2 a b, hpc.1 a, hpc.1 b, hodd]
    simp only [Bool.and_false, Bool.xor_false]
  · intro a b c
    rw [moment3_shift, hpc.2 b c, hpc.2 a c, hpc.2 a b,
        hpc.1 c, hpc.1 b, hpc.1 a, hodd]
    simp only [Bool.and_false, Bool.xor_false]

/-! ### 4. Dropping Zero Vectors and Theorem 1 (Universal Oddness) -/

def dropZero {n : Nat} : List (Vec n) → List (Vec n)
  | []      => []
  | y :: ys => if vbeq y (vzero n) then dropZero ys else y :: dropZero ys

theorem moment1_dropZero {n : Nat} (S : List (Vec n)) (a : Fin n) :
    moment1 (dropZero S) a = moment1 S a := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [dropZero]
      cases hb : vbeq y (vzero n) with
      | true =>
          have hy : y = vzero n := (vbeq_true_iff y (vzero n)).mp hb
          dsimp [moment1]
          rw [hy, ih]; exact (Bool.false_xor _).symm
      | false =>
          dsimp [moment1]
          rw [ih]

theorem moment2_dropZero {n : Nat} (S : List (Vec n)) (a b : Fin n) :
    moment2 (dropZero S) a b = moment2 S a b := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [dropZero]
      cases hb : vbeq y (vzero n) with
      | true =>
          have hy : y = vzero n := (vbeq_true_iff y (vzero n)).mp hb
          dsimp [moment2]
          rw [hy, ih]; exact (Bool.false_xor _).symm
      | false =>
          dsimp [moment2]
          rw [ih]

theorem moment3_dropZero {n : Nat} (S : List (Vec n)) (a b c : Fin n) :
    moment3 (dropZero S) a b c = moment3 S a b c := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [dropZero]
      cases hb : vbeq y (vzero n) with
      | true =>
          have hy : y = vzero n := (vbeq_true_iff y (vzero n)).mp hb
          dsimp [moment3]
          rw [hy, ih]; exact (Bool.false_xor _).symm
      | false =>
          dsimp [moment3]
          rw [ih]

theorem dropZero_length_le {n : Nat} (S : List (Vec n)) :
    (dropZero S).length ≤ S.length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
      dsimp [dropZero]
      cases vbeq y (vzero n) <;> dsimp [List.length] <;> omega

theorem dropZero_cons_zero_length {n : Nat} (ys : List (Vec n)) :
    (dropZero (vzero n :: ys)).length ≤ ys.length := by
  dsimp [dropZero]
  rw [(vbeq_true_iff (vzero n) (vzero n)).mpr rfl]
  exact dropZero_length_le ys

/-- Theorem 1 (Constructive Even-Length Reduction):
    Every nonempty even-length parity list S representing a pure-cubic form T
    reduces constructively (via translation by its head element y0 and dropping 0)
    to a strictly shorter list S' representing the exact same pure-cubic form T. -/
def shrinkEvenPureCubic {n : Nat} : List (Vec n) → List (Vec n)
  | []      => []
  | y :: ys => dropZero (shiftList y (y :: ys))

theorem even_pure_cubic_shrink {n : Nat} (S : List (Vec n)) (T : Alt3Form n)
    (hne : S ≠ []) (heven : S.length % 2 = 0) (hrep : RepresentsPureCubic S T) :
    RepresentsPureCubic (shrinkEvenPureCubic S) T ∧
    (shrinkEvenPureCubic S).length < S.length := by
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons y ys =>
      have hsh := shift_preserves_pure_cubic_even y (y :: ys) heven hrep.1
      have hrep' : RepresentsPureCubic (shrinkEvenPureCubic (y :: ys)) T := by
        dsimp [shrinkEvenPureCubic]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a; rw [moment1_dropZero]; exact hsh.1 a
        · intro a b; rw [moment2_dropZero]; exact hsh.2.1 a b
        · intro a b c; rw [moment3_dropZero, hsh.2.2 a b c]; exact hrep.2 a b c
      have hlen : (shrinkEvenPureCubic (y :: ys)).length < (y :: ys).length := by
        dsimp [shrinkEvenPureCubic, shiftList]
        rw [vxor_self y]
        have hle := dropZero_cons_zero_length (shiftList y ys)
        rw [shiftList_length] at hle
        omega
      exact ⟨hrep', hlen⟩

/-- Universal Oddness Corollary: Any minimum-length parity list representing a
    non-Clifford pure-cubic gate U_T MUST have ODD length (hence Delta_OP5 is always even,
    and no pure-cubic gate on any n has Delta_OP5 = 1). -/
theorem min_pure_cubic_length_odd {n : Nat} (S : List (Vec n)) (T : Alt3Form n)
    (hrep : RepresentsPureCubic S T) (hnc : IsNonClifford T)
    (hmin : ∀ S' : List (Vec n), RepresentsPureCubic S' T → S.length ≤ S'.length) :
    S.length % 2 = 1 := by
  cases hm : S.length % 2 with
  | zero =>
      have hne := non_clifford_nonempty hrep hnc
      have hsh := even_pure_cubic_shrink S T hne hm hrep
      have hle := hmin (shrinkEvenPureCubic S) hsh.1
      omega
  | succ r =>
      have hr : r = 0 := by omega
      subst hr; rfl

end SeamIsotropy
