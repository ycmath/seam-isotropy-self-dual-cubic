/-
  SeamIsotropy.BucketSplice — Even-length moment shift identities, the exact
  Affine XOR-Shift Identity, bucket-parity oddness for rank-2 symplectic sets,
  the Master Constructive Gadget-Splice Theorem, Theorem 2B (All-n Bucket-Splice
  at zero parity overhead), and the Rank-4 Bucket-Splice (+2 parity overhead).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments

namespace SeamIsotropy

/-! ### 1. Wedge Product and Even-Length Moment Shifts -/

/-- Alternating wedge product (v ∧ Q)_{a,b,c} over F_2 for a linear form v and
    symmetric bilinear form Q. -/
def wedge12 {n : Nat} (v : Vec n) (Q : Fin n → Fin n → Bool) (a b c : Fin n) : Bool :=
  xor (v a && Q b c) (xor (v b && Q a c) (v c && Q a b))

theorem wedge12_zero_left {n : Nat} (Q : Fin n → Fin n → Bool) (a b c : Fin n) :
    wedge12 (vzero n) Q a b c = false := by
  dsimp [wedge12, vzero]; rfl

private theorem xor3_linear (a1 a2 b1 b2 c1 c2 q1 q2 q3 : Bool) :
    xor (xor a1 a2 && q1) (xor (xor b1 b2 && q2) (xor c1 c2 && q3)) =
      xor (xor (a1 && q1) (xor (b1 && q2) (c1 && q3)))
          (xor (a2 && q1) (xor (b2 && q2) (c2 && q3))) := by
  have hdist : ∀ x y z : Bool, (xor x y && z) = xor (x && z) (y && z) := by decide
  rw [hdist, hdist, hdist]
  have hre : ∀ p1 p2 p3 r1 r2 r3 : Bool,
      xor (xor p1 r1) (xor (xor p2 r2) (xor p3 r3)) =
        xor (xor p1 (xor p2 p3)) (xor r1 (xor r2 r3)) := by decide
  exact hre _ _ _ _ _ _

theorem wedge12_vxor_left {n : Nat} (u v : Vec n) (Q : Fin n → Fin n → Bool) (a b c : Fin n) :
    wedge12 (vxor u v) Q a b c = xor (wedge12 u Q a b c) (wedge12 v Q a b c) :=
  xor3_linear (u a) (v a) (u b) (v b) (u c) (v c) (Q b c) (Q a c) (Q a b)

theorem wedge12_congr_Q {n : Nat} (v : Vec n) {Q1 Q2 : Fin n → Fin n → Bool}
    (hQ : ∀ a b, Q1 a b = Q2 a b) (a b c : Fin n) :
    wedge12 v Q1 a b c = wedge12 v Q2 a b c := by
  dsimp [wedge12]
  rw [hQ b c, hQ a c, hQ a b]

private theorem xor3_linear_right (v1 v2 v3 p1 r1 p2 r2 p3 r3 : Bool) :
    xor (v1 && xor p1 r1) (xor (v2 && xor p2 r2) (v3 && xor p3 r3)) =
      xor (xor (v1 && p1) (xor (v2 && p2) (v3 && p3)))
          (xor (v1 && r1) (xor (v2 && r2) (v3 && r3))) := by
  have hdist : ∀ v p r : Bool, (v && xor p r) = xor (v && p) (v && r) := by decide
  rw [hdist, hdist, hdist]
  have hre : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      xor (xor a1 b1) (xor (xor a2 b2) (xor a3 b3)) =
        xor (xor a1 (xor a2 a3)) (xor b1 (xor b2 b3)) := by decide
  exact hre _ _ _ _ _ _

theorem wedge12_vxor_Q {n : Nat} (v : Vec n) (Q1 Q2 : Fin n → Fin n → Bool) (a b c : Fin n) :
    wedge12 v (fun x y => xor (Q1 x y) (Q2 x y)) a b c =
      xor (wedge12 v Q1 a b c) (wedge12 v Q2 a b c) :=
  xor3_linear_right (v a) (v b) (v c) (Q1 b c) (Q2 b c) (Q1 a c) (Q2 a c) (Q1 a b) (Q2 a b)

theorem moment1_shift_even {n : Nat} (v : Vec n) (S : List (Vec n))
    (heven : S.length % 2 = 0) (a : Fin n) :
    moment1 (shiftList v S) a = moment1 S a := by
  rw [moment1_shift, oddBool_even heven, Bool.and_false, Bool.xor_false]

theorem moment2_shift_even {n : Nat} (v : Vec n) (S : List (Vec n))
    (heven : S.length % 2 = 0) (a b : Fin n) :
    moment2 (shiftList v S) a b =
      xor (moment2 S a b) (xor (v a && moment1 S b) (v b && moment1 S a)) := by
  rw [moment2_shift, oddBool_even heven]
  simp only [Bool.and_false, Bool.xor_false]

theorem moment2_shift_even_m1_zero {n : Nat} (v : Vec n) (S : List (Vec n))
    (heven : S.length % 2 = 0) (hm1 : ∀ i, moment1 S i = false) (a b : Fin n) :
    moment2 (shiftList v S) a b = moment2 S a b := by
  rw [moment2_shift_even v S heven a b, hm1 a, hm1 b]
  simp only [Bool.and_false, Bool.xor_false]

theorem moment3_shift_even_m1_zero {n : Nat} (v : Vec n) (S : List (Vec n))
    (heven : S.length % 2 = 0) (hm1 : ∀ i, moment1 S i = false) (a b c : Fin n) :
    moment3 (shiftList v S) a b c =
      xor (moment3 S a b c) (wedge12 v (moment2 S) a b c) := by
  rw [moment3_shift, oddBool_even heven, hm1 a, hm1 b, hm1 c]
  dsimp [wedge12]
  simp only [Bool.and_false, Bool.xor_false]

/-! ### 2. Exact Integer and Mod-8 Affine XOR-Shift Identity -/

/-- Exact integer conversion of a Boolean bit. -/
def boolToInt (b : Bool) : Int := if b then 1 else 0

/-- Signed parity phase polynomial F(x) = sum_{(alpha, y) in S} alpha * <y, x>. -/
def phasePoly {n : Nat} : List (Int × Vec n) → Vec n → Int
  | [],            _ => 0
  | (a, y) :: rest, x => a * boolToInt (vdot y x) + phasePoly rest x

/-- Sum of integer coefficients of a signed parity list. -/
def coeffSum {n : Nat} : List (Int × Vec n) → Int
  | []            => 0
  | (a, _) :: rest => a + coeffSum rest

/-- Shift every parity vector in a signed list by u (preserving length and signs). -/
def shiftSignedList {n : Nat} (u : Vec n) : List (Int × Vec n) → List (Int × Vec n)
  | []            => []
  | (a, y) :: rest => (a, vxor u y) :: shiftSignedList u rest

/-- Negate all integer signs in a signed parity list (preserving length). -/
def negateSignedList {n : Nat} : List (Int × Vec n) → List (Int × Vec n)
  | []            => []
  | (a, y) :: rest => (-a, y) :: negateSignedList rest

theorem shiftSignedList_length {n : Nat} (u : Vec n) (S : List (Int × Vec n)) :
    (shiftSignedList u S).length = S.length := by
  induction S with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨a, y⟩
      dsimp [shiftSignedList]; omega

theorem negateSignedList_length {n : Nat} (S : List (Int × Vec n)) :
    (negateSignedList S).length = S.length := by
  induction S with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨a, y⟩
      dsimp [negateSignedList]; omega

/-- Pointwise Affine XOR-Shift Identity over Int:
    (1 - 2*l) * b = (l XOR b) - l. -/
theorem affine_xor_shift_bit (l b : Bool) :
    (1 - 2 * boolToInt l) * boolToInt b = boolToInt (xor l b) - boolToInt l := by
  cases l <;> cases b <;> rfl

/-- Exact Linear XOR-Shift Identity on a signed phase polynomial:
    (1 - 2 * <u, x>) * F(x) = F^{⊕u}(x) - (sum alpha_j) * <u, x>. -/
theorem linear_xor_shift_phasePoly {n : Nat} (u : Vec n) (S : List (Int × Vec n)) (x : Vec n) :
    (1 - 2 * boolToInt (vdot u x)) * phasePoly S x =
      phasePoly (shiftSignedList u S) x - coeffSum S * boolToInt (vdot u x) := by
  induction S with
  | nil =>
      dsimp [phasePoly, shiftSignedList, coeffSum]
      omega
  | cons p rest ih =>
      rcases p with ⟨a, y⟩
      dsimp [phasePoly, shiftSignedList, coeffSum]
      rw [vdot_vxor_left u y x]
      have hbit := affine_xor_shift_bit (vdot u x) (vdot y x)
      have hmul : (1 - 2 * boolToInt (vdot u x)) * (a * boolToInt (vdot y x)) =
          a * (boolToInt (xor (vdot u x) (vdot y x)) - boolToInt (vdot u x)) := by
        rw [← hbit]
        rw [Int.mul_left_comm]
      rw [Int.mul_add, hmul, ih]
      rw [Int.mul_sub, Int.add_mul]
      omega

/-- Exact Affine XOR-Shift Identity for any affine Boolean function ell(x) = c XOR <u, x>:
    (1 - 2 * ell(x)) * F(x) equals a shifted signed phase polynomial of the EXACT SAME
    length |S| plus an affine Clifford term (c_0 + c_1 * <u, x>). -/
theorem affine_xor_shift_phasePoly {n : Nat} (c : Bool) (u : Vec n)
    (S : List (Int × Vec n)) (x : Vec n) :
    (1 - 2 * boolToInt (xor c (vdot u x))) * phasePoly S x =
      if c then
        phasePoly (negateSignedList (shiftSignedList u S)) x +
          coeffSum S * boolToInt (vdot u x)
      else
        phasePoly (shiftSignedList u S) x -
          coeffSum S * boolToInt (vdot u x) := by
  have hneg : ∀ (T : List (Int × Vec n)), phasePoly (negateSignedList T) x = -phasePoly T x := by
    intro T
    induction T with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨a, y⟩
        dsimp [negateSignedList, phasePoly]
        rw [ih, Int.neg_mul]
        omega
  cases c with
  | false =>
      dsimp
      rw [Bool.false_xor]
      exact linear_xor_shift_phasePoly u S x
  | true =>
      dsimp
      rw [hneg]
      have hlin := linear_xor_shift_phasePoly u S x
      have hsign : 1 - 2 * boolToInt (xor true (vdot u x)) = -(1 - 2 * boolToInt (vdot u x)) := by
        cases vdot u x <;> rfl
      rw [hsign, Int.neg_mul, hlin]
      omega

/-! ### 3. Canonical Symplectic Forms Q_{i0, i1} and Q_{i0, i1} XOR Q_{i2, i3} -/

/-- Canonical rank-2 symplectic form Q_{i0, i1} on Fin n. -/
def qPair {n : Nat} (i0 i1 : Fin n) (a b : Fin n) : Bool :=
  (beqFin a i0 && beqFin b i1) || (beqFin a i1 && beqFin b i0)

/-- Canonical rank-4 symplectic form Q_{i0, i1} XOR Q_{i2, i3} on Fin n. -/
def qRank4 {n : Nat} (i0 i1 i2 i3 : Fin n) (a b : Fin n) : Bool :=
  xor (qPair i0 i1 a b) (qPair i2 i3 a b)

theorem qPair_symm {n : Nat} (i0 i1 a b : Fin n) :
    qPair i0 i1 a b = qPair i0 i1 b a := by
  dsimp [qPair]
  cases beqFin a i0 <;> cases beqFin b i1 <;> cases beqFin a i1 <;> cases beqFin b i0 <;> rfl

theorem qPair_diag {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1) (a : Fin n) :
    qPair i0 i1 a a = false := by
  dsimp [qPair]
  cases h0 : beqFin a i0 with
  | false => simp only [Bool.false_and, Bool.and_false, Bool.or_self]
  | true =>
      have ha : a = i0 := (beqFin_true_iff a i0).mp h0
      subst ha
      have h1 : beqFin a i1 = false := (beqFin_false_iff a i1).mpr h01
      rw [h1]; rfl

theorem qPair_self {n : Nat} (i0 i1 : Fin n) :
    qPair i0 i1 i0 i1 = true := by
  dsimp [qPair]
  rw [beqFin_self, beqFin_self]; rfl

theorem qRank4_symm {n : Nat} (i0 i1 i2 i3 a b : Fin n) :
    qRank4 i0 i1 i2 i3 a b = qRank4 i0 i1 i2 i3 b a := by
  dsimp [qRank4]
  rw [qPair_symm i0 i1 a b, qPair_symm i2 i3 a b]

theorem qRank4_diag {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h23 : i2 ≠ i3) (a : Fin n) :
    qRank4 i0 i1 i2 i3 a a = false := by
  dsimp [qRank4]
  rw [qPair_diag h01 a, qPair_diag h23 a]; rfl

theorem qRank4_i0_i1 {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) :
    qRank4 i0 i1 i2 i3 i0 i1 = true := by
  dsimp [qRank4]
  rw [qPair_self i0 i1]
  dsimp [qPair]
  rw [(beqFin_false_iff i0 i2).mpr h02, (beqFin_false_iff i0 i3).mpr h03]
  rfl

/-! ### 4. Bucket-Parity Oddness for Rank-2 Symplectic Parity Sets -/

/-- Parity (mod 2) of the number of vectors y in S with (y i0, y i1) = (b0, b1). -/
def bucketParity {n : Nat} (i0 i1 : Fin n) (b0 b1 : Bool) : List (Vec n) → Bool
  | []      => false
  | y :: ys => xor ((y i0 == b0) && (y i1 == b1)) (bucketParity i0 i1 b0 b1 ys)

/-- Bucket-parity algebraic relations linking the 4 buckets to length, M_1, and M_2. -/
theorem bucketParity_relations {n : Nat} (i0 i1 : Fin n) (S : List (Vec n)) :
    bucketParity i0 i1 true true S = moment2 S i0 i1 ∧
    xor (bucketParity i0 i1 true false S) (bucketParity i0 i1 true true S) = moment1 S i0 ∧
    xor (bucketParity i0 i1 false true S) (bucketParity i0 i1 true true S) = moment1 S i1 ∧
    xor (xor (bucketParity i0 i1 false false S) (bucketParity i0 i1 true false S))
        (xor (bucketParity i0 i1 false true S) (bucketParity i0 i1 true true S)) =
      oddBool S.length := by
  induction S with
  | nil =>
      refine ⟨rfl, rfl, rfl, rfl⟩
  | cons y ys ih =>
      rcases ih with ⟨h11, h10, h01, hall⟩
      dsimp [bucketParity, moment2, moment1]
      rw [oddBool_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h11]; cases y i0 <;> cases y i1 <;> rfl
      · rw [← h10]
        cases y i0 <;> cases y i1 <;>
          cases bucketParity i0 i1 true false ys <;>
          cases bucketParity i0 i1 true true ys <;> rfl
      · rw [← h01]
        cases y i0 <;> cases y i1 <;>
          cases bucketParity i0 i1 false true ys <;>
          cases bucketParity i0 i1 true true ys <;> rfl
      · rw [← hall]
        cases y i0 <;> cases y i1 <;>
          cases bucketParity i0 i1 false false ys <;>
          cases bucketParity i0 i1 true false ys <;>
          cases bucketParity i0 i1 false true ys <;>
          cases bucketParity i0 i1 true true ys <;> rfl

/-- Every even-size parity set S with M_1(S) = 0 and M_2(S) = Q_{i0, i1} has ODD
    size in all four (i0, i1)-buckets (hence |S| >= 4 and every bucket is nonempty). -/
theorem bucket_parities_all_odd {n : Nat} (i0 i1 : Fin n)
    (S : List (Vec n)) (heven : S.length % 2 = 0)
    (hm1 : ∀ a, moment1 S a = false) (hm2 : ∀ a b, moment2 S a b = qPair i0 i1 a b) :
    bucketParity i0 i1 false false S = true ∧
    bucketParity i0 i1 true false S = true ∧
    bucketParity i0 i1 false true S = true ∧
    bucketParity i0 i1 true true S = true := by
  rcases bucketParity_relations i0 i1 S with ⟨h11, h10, h01_eq, hall⟩
  have hp11 : bucketParity i0 i1 true true S = true := by
    rw [h11, hm2 i0 i1, qPair_self i0 i1]
  have hp10 : bucketParity i0 i1 true false S = true := by
    rw [hp11, hm1 i0] at h10
    cases h : bucketParity i0 i1 true false S <;> rw [h] at h10 <;> first | rfl | cases h10
  have hp01 : bucketParity i0 i1 false true S = true := by
    rw [hp11, hm1 i1] at h01_eq
    cases h : bucketParity i0 i1 false true S <;> rw [h] at h01_eq <;> first | rfl | cases h01_eq
  have hp00 : bucketParity i0 i1 false false S = true := by
    rw [hp10, hp01, hp11, oddBool_even heven] at hall
    cases h : bucketParity i0 i1 false false S <;> rw [h] at hall <;> first | rfl | cases hall
  exact ⟨hp00, hp10, hp01, hp11⟩

/-! ### 5. Master Constructive Gadget-Splice Theorem (All n, Arbitrary Q) -/

/-- Constructive splice of two even-length parity lists A, B sharing the same
    order-2 moment Q, mediated by any even-length gadget K with order-2 moment Q,
    producing an even-length list of size |A| + |B| + |K| - 4 with exact order-3
    moment T(A) XOR T(B) XOR T(K) XOR (target ∧ Q). -/
def gadgetSplice {n : Nat} (A B K : List (Vec n)) (target : Vec n) : List (Vec n) :=
  match A, B, K with
  | a0 :: a1 :: aRest, b0 :: bRest, k0 :: k1 :: kRest =>
      let yA := vxor a0 a1
      let aPrime := shiftList a0 aRest
      let sK := vxor yA k0
      let z2 := vxor sK k1
      let kPrime := shiftList sK kRest
      let wB := vxor b0 z2
      let bPrime := shiftList wB bRest
      let sHat := vzero n :: (aPrime ++ bPrime ++ kPrime)
      let delta := vxor target (vxor a0 (vxor wB sK))
      shiftList delta sHat
  | _, _, _ => []

private theorem xor_cancel_3 (x y a b c q : Bool)
    (h1 : xor false (xor x a) = q) (h2 : xor y b = q) (h3 : xor x (xor y c) = q) :
    xor false (xor (xor a b) c) = q := by
  revert x y a b c q h1 h2 h3
  decide

private theorem xor_cancel_m3 (x y a b c : Bool) :
    xor false (xor (xor a b) c) =
      xor (xor false (xor x a)) (xor (xor y b) (xor x (xor y c))) := by
  revert x y a b c
  decide

private theorem xor_delta_cancel (a b c t u v w : Bool) :
    xor (xor (xor a u) (xor (xor b v) (xor c w)))
        (xor t (xor u (xor v w))) =
    xor a (xor b (xor c t)) := by
  revert a b c t u v w
  decide
theorem even_nonzero_moment2_ge2 {n : Nat} (S : List (Vec n)) (a b : Fin n)
    (heven : S.length % 2 = 0) (hnz : moment2 S a b = true) :
    ∃ y0 y1 rest, S = y0 :: y1 :: rest := by
  cases S with
  | nil => dsimp [moment2] at hnz; cases hnz
  | cons y0 ys =>
      cases ys with
      | nil => dsimp [List.length] at heven; cases heven
      | cons y1 rest => exact ⟨y0, y1, rest, rfl⟩

/-- Master Constructive Gadget-Splice Theorem:
    For ANY quadratic form Q on Fin n, ANY even-length lists A, B, K (with |A|, |K| >= 2,
    |B| >= 1) having M_1 = 0 and M_2 = Q, and ANY shift target : Vec n:
    1. |gadgetSplice A B K target| = |A| + |B| + |K| - 4 (and is even),
    2. M_1(gadgetSplice A B K target) = 0,
    3. M_2(gadgetSplice A B K target) = Q,
    4. M_3(gadgetSplice A B K target) = M_3(A) XOR M_3(B) XOR M_3(K) XOR (target ∧ Q)
       identically on ALL triples (a, b, c) (including diagonals). -/
theorem general_gadget_splice {n : Nat} (Q : Fin n → Fin n → Bool)
    (A B K : List (Vec n)) (target : Vec n)
    (hA2 : 2 ≤ A.length) (hB1 : 1 ≤ B.length) (hK2 : 2 ≤ K.length)
    (hAev : A.length % 2 = 0) (hBev : B.length % 2 = 0) (hKev : K.length % 2 = 0)
    (hAm1 : ∀ a, moment1 A a = false) (hBm1 : ∀ a, moment1 B a = false)
    (hKm1 : ∀ a, moment1 K a = false)
    (hAm2 : ∀ a b, moment2 A a b = Q a b) (hBm2 : ∀ a b, moment2 B a b = Q a b)
    (hKm2 : ∀ a b, moment2 K a b = Q a b) :
    (gadgetSplice A B K target).length + 4 = A.length + B.length + K.length ∧
    (gadgetSplice A B K target).length % 2 = 0 ∧
    (∀ a, moment1 (gadgetSplice A B K target) a = false) ∧
    (∀ a b, moment2 (gadgetSplice A B K target) a b = Q a b) ∧
    (∀ a b c, moment3 (gadgetSplice A B K target) a b c =
      xor (moment3 A a b c)
          (xor (moment3 B a b c)
               (xor (moment3 K a b c) (wedge12 target Q a b c)))) := by
  cases A with
  | nil => dsimp [List.length] at hA2; omega
  | cons a0 aTail =>
    cases aTail with
    | nil => dsimp [List.length] at hA2; omega
    | cons a1 aRest =>
      cases B with
      | nil => dsimp [List.length] at hB1; omega
      | cons b0 bRest =>
        cases K with
        | nil => dsimp [List.length] at hK2; omega
        | cons k0 kTail =>
          cases kTail with
          | nil => dsimp [List.length] at hK2; omega
          | cons k1 kRest =>
            let yA := vxor a0 a1
            let aPrime := shiftList a0 aRest
            let sK := vxor yA k0
            let z2 := vxor sK k1
            let kPrime := shiftList sK kRest
            let wB := vxor b0 z2
            let bPrime := shiftList wB bRest
            let sHat := vzero n :: (aPrime ++ bPrime ++ kPrime)
            let delta := vxor target (vxor a0 (vxor wB sK))
            have hdef : gadgetSplice (a0 :: a1 :: aRest) (b0 :: bRest) (k0 :: k1 :: kRest) target =
                shiftList delta sHat := rfl
            have hlen_hat : sHat.length + 4 =
                (a0 :: a1 :: aRest).length + (b0 :: bRest).length + (k0 :: k1 :: kRest).length := by
              dsimp [sHat, aPrime, bPrime, kPrime]
              rw [List.length_append, List.length_append,
                  shiftList_length, shiftList_length, shiftList_length]
              omega
            have hhat_ev : sHat.length % 2 = 0 := by omega
            have hlen_final : (shiftList delta sHat).length + 4 =
                (a0 :: a1 :: aRest).length + (b0 :: bRest).length + (k0 :: k1 :: kRest).length := by
              rw [shiftList_length]; exact hlen_hat
            have hfinal_ev : (shiftList delta sHat).length % 2 = 0 := by omega
            -- Exact cancellation identities for the shifted head elements
            have hsk_k0 : vxor sK k0 = yA := by
              dsimp [sK]; rw [vxor_assoc, vxor_self, vxor_zero_right]
            have hwb_b0 : vxor wB b0 = z2 := by
              dsimp [wB]; rw [vxor_comm b0 z2, vxor_assoc, vxor_self, vxor_zero_right]
            -- Relating moments of aPrime, bPrime, kPrime to full shifted lists
            have hshA_eq : shiftList a0 (a0 :: a1 :: aRest) = vzero n :: yA :: aPrime := by
              dsimp [shiftList, yA, aPrime]; rw [vxor_self]
            have hshB_eq : shiftList wB (b0 :: bRest) = z2 :: bPrime := by
              dsimp [shiftList, bPrime]; rw [hwb_b0]
            have hshK_eq : shiftList sK (k0 :: k1 :: kRest) = yA :: z2 :: kPrime := by
              dsimp [shiftList, kPrime, z2]; rw [hsk_k0]
            -- moment1 of sHat = false
            have hhat_m1 : ∀ a, moment1 sHat a = false := by
              intro a
              have hA1 := moment1_shift_even a0 (a0 :: a1 :: aRest) hAev a
              have hB1' := moment1_shift_even wB (b0 :: bRest) hBev a
              have hK1 := moment1_shift_even sK (k0 :: k1 :: kRest) hKev a
              rw [hshA_eq, hAm1 a] at hA1
              rw [hshB_eq, hBm1 a] at hB1'
              rw [hshK_eq, hKm1 a] at hK1
              dsimp [moment1, vzero] at hA1 hB1' hK1
              dsimp [sHat, moment1, vzero]
              rw [moment1_append, moment1_append]
              exact xor_cancel_3 (yA a) (z2 a) (moment1 aPrime a) (moment1 bPrime a) (moment1 kPrime a) false hA1 hB1' hK1
            -- moment2 of sHat = Q
            have hhat_m2 : ∀ a b, moment2 sHat a b = Q a b := by
              intro a b
              have hA2' := moment2_shift_even_m1_zero a0 (a0 :: a1 :: aRest) hAev hAm1 a b
              have hB2' := moment2_shift_even_m1_zero wB (b0 :: bRest) hBev hBm1 a b
              have hK2' := moment2_shift_even_m1_zero sK (k0 :: k1 :: kRest) hKev hKm1 a b
              rw [hshA_eq, hAm2 a b] at hA2'
              rw [hshB_eq, hBm2 a b] at hB2'
              rw [hshK_eq, hKm2 a b] at hK2'
              dsimp [moment2, vzero] at hA2' hB2' hK2'
              dsimp [sHat, moment2, vzero]
              rw [moment2_append, moment2_append]
              exact xor_cancel_3 (yA a && yA b) (z2 a && z2 b)
                (moment2 aPrime a b) (moment2 bPrime a b) (moment2 kPrime a b) (Q a b) hA2' hB2' hK2'
            -- moment3 of sHat
            have hhat_m3 : ∀ a b c, moment3 sHat a b c =
                xor (moment3 (shiftList a0 (a0 :: a1 :: aRest)) a b c)
                    (xor (moment3 (shiftList wB (b0 :: bRest)) a b c)
                         (moment3 (shiftList sK (k0 :: k1 :: kRest)) a b c)) := by
              intro a b c
              rw [hshA_eq, hshB_eq, hshK_eq]
              dsimp [sHat, moment3, vzero]
              rw [moment3_append, moment3_append]
              exact xor_cancel_m3 (yA a && yA b && yA c) (z2 a && z2 b && z2 c)
                (moment3 aPrime a b c) (moment3 bPrime a b c) (moment3 kPrime a b c)
            -- Assemble all 5 conclusions for shiftList delta sHat
            rw [hdef]
            refine ⟨hlen_final, hfinal_ev, ?_, ?_, ?_⟩
            · intro a
              rw [moment1_shift_even delta sHat hhat_ev a, hhat_m1 a]
            · intro a b
              rw [moment2_shift_even_m1_zero delta sHat hhat_ev hhat_m1 a b, hhat_m2 a b]
            · intro a b c
              rw [moment3_shift_even_m1_zero delta sHat hhat_ev hhat_m1 a b c,
                  hhat_m3 a b c,
                  moment3_shift_even_m1_zero a0 _ hAev hAm1 a b c,
                  moment3_shift_even_m1_zero wB _ hBev hBm1 a b c,
                  moment3_shift_even_m1_zero sK _ hKev hKm1 a b c,
                  wedge12_congr_Q delta hhat_m2 a b c,
                  wedge12_congr_Q a0 hAm2 a b c,
                  wedge12_congr_Q wB hBm2 a b c,
                  wedge12_congr_Q sK hKm2 a b c]
              have hwd : wedge12 delta Q a b c =
                  xor (wedge12 target Q a b c)
                      (xor (wedge12 a0 Q a b c)
                           (xor (wedge12 wB Q a b c) (wedge12 sK Q a b c))) := by
                dsimp [delta]
                rw [wedge12_vxor_left, wedge12_vxor_left, wedge12_vxor_left]
              rw [hwd]
              exact xor_delta_cancel _ _ _ _ _ _ _

/-! ### 6. Theorem 2B: All-n Rank-2 Bucket-Splice (Zero Parity Overhead) -/

/-- Canonical 4-vector gadget for rank-2 Q_{i0, i1}: {0, e_{i0}, e_{i1}, e_{i0} XOR e_{i1}}. -/
def base4 {n : Nat} (i0 i1 : Fin n) : List (Vec n) :=
  [vzero n, unitVec n i0, unitVec n i1, vxor (unitVec n i0) (unitVec n i1)]

theorem base4_moments {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1) :
    (base4 i0 i1).length = 4 ∧
    (∀ a, moment1 (base4 i0 i1) a = false) ∧
    (∀ a b, moment2 (base4 i0 i1) a b = qPair i0 i1 a b) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c → moment3 (base4 i0 i1) a b c = false) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a
    dsimp [base4, moment1, vzero, unitVec, vxor]
    cases beqFin a i0 <;> cases beqFin a i1 <;> rfl
  · intro a b
    dsimp [base4, moment2, vzero, unitVec, vxor, qPair]
    have hdisj : ∀ x : Fin n, beqFin x i0 = true → beqFin x i1 = false := by
      intro x hx
      have hx0 : x = i0 := (beqFin_true_iff x i0).mp hx
      subst hx0
      exact (beqFin_false_iff x i1).mpr h01
    cases ha0 : beqFin a i0 with
    | true =>
        rw [hdisj a ha0]
        cases hb0 : beqFin b i0 with
        | true => rw [hdisj b hb0]; rfl
        | false => cases beqFin b i1 <;> rfl
    | false =>
        cases ha1 : beqFin a i1 <;> cases hb0 : beqFin b i0 with
        | true => rw [hdisj b hb0]; rfl
        | false => cases beqFin b i1 <;> rfl
  · intro a b c hab hbc hac
    dsimp [base4, moment3, vzero, unitVec, vxor]
    -- Each of a, b, c can match at most one of {i0, i1}; with 3 distinct indices,
    -- at least one of a, b, c matches neither i0 nor i1.
    have hneq_at : ∀ (x y z : Fin n), x ≠ y → beqFin x z = true → beqFin y z = false := by
      intro x y z hxy hxz
      have h1 : x = z := (beqFin_true_iff x z).mp hxz
      subst h1
      exact (beqFin_false_iff y x).mpr (fun h => hxy h.symm)
    cases ha0 : beqFin a i0 with
    | true =>
        rw [hneq_at a b i0 hab ha0, hneq_at a c i0 hac ha0]
        cases hb1 : beqFin b i1 with
        | true => rw [hneq_at b c i1 hbc hb1]; cases beqFin a i1 <;> rfl
        | false => cases beqFin a i1 <;> cases beqFin c i1 <;> rfl
    | false =>
        cases ha1 : beqFin a i1 with
        | true =>
            rw [hneq_at a b i1 hab ha1, hneq_at a c i1 hac ha1]
            cases hb0 : beqFin b i0 with
            | true => rw [hneq_at b c i0 hbc hb0]; rfl
            | false => cases beqFin c i0 <;> rfl
        | false =>
            simp only [Bool.false_and, Bool.false_xor]

/-- Constructive rank-2 Bucket-Splice (Theorem 2B). -/
def bucketSplice {n : Nat} (i0 i1 : Fin n) (S2 S3 : List (Vec n)) (target : Vec n) :
    List (Vec n) :=
  gadgetSplice S2 S3 (base4 i0 i1) target

/-- Theorem 2B (All-n Bucket-Splice Lemma):
    For ALL n, any distinct i0 != i1, any even-length parity lists S2, S3 with
    M_1 = 0 and M_2 = Q_{i0, i1}, and any target : Vec n:
    bucketSplice i0 i1 S2 S3 target has exact even length |S2| + |S3|,
    M_1 = 0, M_2 = Q_{i0, i1}, and exact cubic moment
    M_3(S2) XOR M_3(S3) XOR (target ∧ Q_{i0, i1}) on all distinct triples (a, b, c). -/
theorem bucket_splice_all_n {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (S2 S3 : List (Vec n)) (target : Vec n)
    (heven2 : S2.length % 2 = 0) (heven3 : S3.length % 2 = 0)
    (hm1_2 : ∀ a, moment1 S2 a = false) (hm1_3 : ∀ a, moment1 S3 a = false)
    (hm2_2 : ∀ a b, moment2 S2 a b = qPair i0 i1 a b)
    (hm2_3 : ∀ a b, moment2 S3 a b = qPair i0 i1 a b) :
    (bucketSplice i0 i1 S2 S3 target).length = S2.length + S3.length ∧
    (bucketSplice i0 i1 S2 S3 target).length % 2 = 0 ∧
    (∀ a, moment1 (bucketSplice i0 i1 S2 S3 target) a = false) ∧
    (∀ a b, moment2 (bucketSplice i0 i1 S2 S3 target) a b = qPair i0 i1 a b) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      moment3 (bucketSplice i0 i1 S2 S3 target) a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S3 a b c) (wedge12 target (qPair i0 i1) a b c))) := by
  have h2_ge2 : 2 ≤ S2.length := by
    have hnz : moment2 S2 i0 i1 = true := by rw [hm2_2 i0 i1, qPair_self i0 i1]
    rcases even_nonzero_moment2_ge2 S2 i0 i1 heven2 hnz with ⟨_, _, _, rfl⟩
    dsimp [List.length]; omega
  have h3_ge1 : 1 ≤ S3.length := by
    have hnz : moment2 S3 i0 i1 = true := by rw [hm2_3 i0 i1, qPair_self i0 i1]
    rcases even_nonzero_moment2_ge2 S3 i0 i1 heven3 hnz with ⟨_, _, _, rfl⟩
    dsimp [List.length]; omega
  rcases base4_moments h01 with ⟨hbLen, hb1, hb2, hb3⟩
  have hK2 : 2 ≤ (base4 i0 i1).length := by omega
  have hKev : (base4 i0 i1).length % 2 = 0 := by omega
  rcases general_gadget_splice (qPair i0 i1) S2 S3 (base4 i0 i1) target
    h2_ge2 h3_ge1 hK2 heven2 heven3 hKev hm1_2 hm1_3 hb1 hm2_2 hm2_3 hb2 with
    ⟨hlen, hev, hm1, hm2, hm3⟩
  dsimp [bucketSplice]
  refine ⟨by omega, hev, hm1, hm2, ?_⟩
  intro a b c hab hbc hac
  rw [hm3 a b c, hb3 a b c hab hbc hac, Bool.false_xor]

/-- Pure-cubic combination corollary: combining S_outer (M_1 = 0, M_2 = Q_{i0, i1})
    with bucketSplice i0 i1 S2 S3 target yields a pure-cubic list of length
    |S_outer| + |S2| + |S3| matching M_3 on ALL triples (a, b, c) including diagonals. -/
theorem bucket_splice_pure_cubic_all_n {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1)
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
    RepresentsPureCubic (S_outer ++ bucketSplice i0 i1 S2 S3 target) T ∧
    (S_outer ++ bucketSplice i0 i1 S2 S3 target).length =
      S_outer.length + S2.length + S3.length := by
  rcases bucket_splice_all_n h01 S2 S3 target heven2 heven3 hm1_2 hm1_3 hm2_2 hm2_3 with
    ⟨hlen, _, hm1, hm2, hm3⟩
  have hpc : IsPureCubicList (S_outer ++ bucketSplice i0 i1 S2 S3 target) := by
    refine ⟨?_, ?_⟩
    · intro a; rw [moment1_append, hm1_o a, hm1 a]; rfl
    · intro a b; rw [moment2_append, hm2_o a b, hm2 a b]; cases qPair i0 i1 a b <;> rfl
  refine ⟨⟨hpc, ?_⟩, ?_⟩
  · intro a b c
    by_cases hab : a = b
    · subst hab
      rw [moment3_diag_12, hpc.2 a c, T.alt12 a c]
    · by_cases hbc : b = c
      · subst hbc
        have hdiag : moment3 (S_outer ++ bucketSplice i0 i1 S2 S3 target) a b b =
            moment2 (S_outer ++ bucketSplice i0 i1 S2 S3 target) a b := by
          induction (S_outer ++ bucketSplice i0 i1 S2 S3 target) with
          | nil => rfl
          | cons y ys ih => dsimp [moment3, moment2]; rw [ih]; cases y a <;> cases y b <;> rfl
        rw [hdiag, hpc.2 a b, T.sym12 a b b, T.sym23 b a b, T.alt12 b a]
      · by_cases hac : a = c
        · subst hac
          have hdiag : moment3 (S_outer ++ bucketSplice i0 i1 S2 S3 target) a b a =
              moment2 (S_outer ++ bucketSplice i0 i1 S2 S3 target) a b := by
            induction (S_outer ++ bucketSplice i0 i1 S2 S3 target) with
            | nil => rfl
            | cons y ys ih => dsimp [moment3, moment2]; rw [ih]; cases y a <;> cases y b <;> rfl
          rw [hdiag, hpc.2 a b, T.sym23 a b a, T.alt12 a b]
        · rw [moment3_append, hm3 a b c hab hbc hac, hT a b c hab hbc hac]
  · rw [List.length_append, hlen]; omega

/-! ### 7. Rank-4 Bucket-Splice (+2 Parity Overhead for (4, 1) k = 2 Closure) -/

/-- Plain 6-vector rank-4 gadget: M_1 = 0, M_2 = Q_{i0,i1} XOR Q_{i2,i3}, T = 0. -/
def k6Plain {n : Nat} (i0 i1 i2 i3 : Fin n) : List (Vec n) :=
  let e0 := unitVec n i0
  let e1 := unitVec n i1
  let e2 := unitVec n i2
  let e3 := unitVec n i3
  [e0, e1, vxor e0 e1, e2, e3, vxor e2 e3]

/-- Sigma 6-vector rank-4 gadget: M_1 = 0, M_2 = Q_{i0,i1} XOR Q_{i2,i3},
    T = (e_{i0} XOR e_{i1} XOR e_{i2} XOR e_{i3}) ∧ Q_{i0,i1}. -/
def k6Sigma {n : Nat} (i0 i1 i2 i3 : Fin n) : List (Vec n) :=
  let e0 := unitVec n i0
  let e1 := unitVec n i1
  let e2 := unitVec n i2
  let e3 := unitVec n i3
  let e23 := vxor e2 e3
  [vzero n, e2, e3, vxor e0 e23, vxor e1 e23, vxor (vxor e0 e1) e23]

/-- Helper classifier mapping Fin n into Fin 5 relative to 4 distinct indices. -/
def classify4 {n : Nat} (i0 i1 i2 i3 x : Fin n) : Fin 5 :=
  match beqFin x i0 with
  | true => 0
  | false =>
    match beqFin x i1 with
    | true => 1
    | false =>
      match beqFin x i2 with
      | true => 2
      | false =>
        match beqFin x i3 with
        | true => 3
        | false => 4

private def symE (k : Fin 4) (c : Fin 5) : Bool := decide (c.1 = k.1)

private theorem classify4_beq {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (x : Fin n) :
    beqFin x i0 = symE 0 (classify4 i0 i1 i2 i3 x) ∧
    beqFin x i1 = symE 1 (classify4 i0 i1 i2 i3 x) ∧
    beqFin x i2 = symE 2 (classify4 i0 i1 i2 i3 x) ∧
    beqFin x i3 = symE 3 (classify4 i0 i1 i2 i3 x) := by
  dsimp [classify4]
  cases h0 : beqFin x i0 with
  | true =>
      have hx : x = i0 := (beqFin_true_iff x i0).mp h0
      subst hx
      rw [(beqFin_false_iff x i1).mpr h01,
          (beqFin_false_iff x i2).mpr h02,
          (beqFin_false_iff x i3).mpr h03]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
      cases h1 : beqFin x i1 with
      | true =>
          have hx : x = i1 := (beqFin_true_iff x i1).mp h1
          subst hx
          rw [(beqFin_false_iff x i2).mpr h12,
              (beqFin_false_iff x i3).mpr h13]
          exact ⟨rfl, rfl, rfl, rfl⟩
      | false =>
          cases h2 : beqFin x i2 with
          | true =>
              have hx : x = i2 := (beqFin_true_iff x i2).mp h2
              subst hx
              rw [(beqFin_false_iff x i3).mpr h23]
              exact ⟨rfl, rfl, rfl, rfl⟩
          | false =>
              cases h3 : beqFin x i3 with
              | true => exact ⟨rfl, rfl, rfl, rfl⟩
              | false => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem classify4_ne {n : Nat} {i0 i1 i2 i3 x y : Fin n}
    (hxy : x ≠ y) (h : classify4 i0 i1 i2 i3 x = classify4 i0 i1 i2 i3 y) :
    classify4 i0 i1 i2 i3 x = 4 := by
  dsimp [classify4] at h ⊢
  cases hx0 : beqFin x i0 with
  | true =>
      have hx : x = i0 := (beqFin_true_iff x i0).mp hx0
      subst hx
      rw [hx0, (beqFin_false_iff y x).mpr (fun e => hxy e.symm)] at h
      cases hy1 : beqFin y i1 <;> rw [hy1] at h <;>
        cases hy2 : beqFin y i2 <;> rw [hy2] at h <;>
        cases hy3 : beqFin y i3 <;> rw [hy3] at h <;> cases h
  | false =>
      rw [hx0] at h
      cases hx1 : beqFin x i1 with
      | true =>
          have hx : x = i1 := (beqFin_true_iff x i1).mp hx1
          subst hx
          rw [hx1, (beqFin_false_iff y x).mpr (fun e => hxy e.symm)] at h
          cases hy0 : beqFin y i0 <;> rw [hy0] at h <;>
            cases hy2 : beqFin y i2 <;> rw [hy2] at h <;>
            cases hy3 : beqFin y i3 <;> rw [hy3] at h <;> cases h
      | false =>
          rw [hx1] at h
          cases hx2 : beqFin x i2 with
          | true =>
              have hx : x = i2 := (beqFin_true_iff x i2).mp hx2
              subst hx
              rw [hx2, (beqFin_false_iff y x).mpr (fun e => hxy e.symm)] at h
              cases hy0 : beqFin y i0 <;> rw [hy0] at h <;>
                cases hy1 : beqFin y i1 <;> rw [hy1] at h <;>
                cases hy3 : beqFin y i3 <;> rw [hy3] at h <;> cases h
          | false =>
              rw [hx2] at h
              cases hx3 : beqFin x i3 with
              | true =>
                  have hx : x = i3 := (beqFin_true_iff x i3).mp hx3
                  subst hx
                  rw [hx3, (beqFin_false_iff y x).mpr (fun e => hxy e.symm)] at h
                  cases hy0 : beqFin y i0 <;> rw [hy0] at h <;>
                    cases hy1 : beqFin y i1 <;> rw [hy1] at h <;>
                    cases hy2 : beqFin y i2 <;> rw [hy2] at h <;> cases h
              | false => rfl

-- Finite 5-symbol kernels verified by decide (5^2 = 25 and 5^3 = 125 cases)
private def symQPair (k0 k1 : Fin 4) (a b : Fin 5) : Bool :=
  (symE k0 a && symE k1 b) || (symE k1 a && symE k0 b)

private theorem k6Plain_m1_fin5 : ∀ ca : Fin 5,
    xor (symE 0 ca) (xor (symE 1 ca) (xor (xor (symE 0 ca) (symE 1 ca))
      (xor (symE 2 ca) (xor (symE 3 ca) (xor (xor (symE 2 ca) (symE 3 ca)) false))))) = false := by
  decide

private theorem k6Plain_m2_fin5 : ∀ ca cb : Fin 5,
    xor (symE 0 ca && symE 0 cb)
      (xor (symE 1 ca && symE 1 cb)
        (xor (xor (symE 0 ca) (symE 1 ca) && xor (symE 0 cb) (symE 1 cb))
          (xor (symE 2 ca && symE 2 cb)
            (xor (symE 3 ca && symE 3 cb)
              (xor (xor (symE 2 ca) (symE 3 ca) && xor (symE 2 cb) (symE 3 cb)) false))))) =
    xor (symQPair 0 1 ca cb) (symQPair 2 3 ca cb) := by
  decide

private theorem k6Plain_m3_fin5 : ∀ ca cb cc : Fin 5,
    (ca = cb → ca = 4) → (cb = cc → cb = 4) → (ca = cc → ca = 4) →
    xor (symE 0 ca && symE 0 cb && symE 0 cc)
      (xor (symE 1 ca && symE 1 cb && symE 1 cc)
        (xor (xor (symE 0 ca) (symE 1 ca) && xor (symE 0 cb) (symE 1 cb) && xor (symE 0 cc) (symE 1 cc))
          (xor (symE 2 ca && symE 2 cb && symE 2 cc)
            (xor (symE 3 ca && symE 3 cb && symE 3 cc)
              (xor (xor (symE 2 ca) (symE 3 ca) && xor (symE 2 cb) (symE 3 cb) && xor (symE 2 cc) (symE 3 cc))
                false))))) = false := by
  decide

private def k6sRow3 (c : Fin 5) : Bool := xor (symE 0 c) (xor (symE 2 c) (symE 3 c))
private def k6sRow4 (c : Fin 5) : Bool := xor (symE 1 c) (xor (symE 2 c) (symE 3 c))
private def k6sRow5 (c : Fin 5) : Bool := xor (xor (symE 0 c) (symE 1 c)) (xor (symE 2 c) (symE 3 c))

private theorem k6Sigma_m1_fin5 : ∀ ca : Fin 5,
    xor false (xor (symE 2 ca) (xor (symE 3 ca)
      (xor (k6sRow3 ca) (xor (k6sRow4 ca) (xor (k6sRow5 ca) false))))) = false := by
  decide

private theorem k6Sigma_m2_fin5 : ∀ ca cb : Fin 5,
    xor false (xor (symE 2 ca && symE 2 cb) (xor (symE 3 ca && symE 3 cb)
      (xor (k6sRow3 ca && k6sRow3 cb) (xor (k6sRow4 ca && k6sRow4 cb)
        (xor (k6sRow5 ca && k6sRow5 cb) false))))) =
    xor (symQPair 0 1 ca cb) (symQPair 2 3 ca cb) := by
  decide

private theorem k6Sigma_m3_fin5 : ∀ ca cb cc : Fin 5,
    (ca = cb → ca = 4) → (cb = cc → cb = 4) → (ca = cc → ca = 4) →
    xor false (xor (symE 2 ca && symE 2 cb && symE 2 cc)
      (xor (symE 3 ca && symE 3 cb && symE 3 cc)
        (xor (k6sRow3 ca && k6sRow3 cb && k6sRow3 cc)
          (xor (k6sRow4 ca && k6sRow4 cb && k6sRow4 cc)
            (xor (k6sRow5 ca && k6sRow5 cb && k6sRow5 cc) false))))) =
    xor (k6sRow5 ca && symQPair 0 1 cb cc)
      (xor (k6sRow5 cb && symQPair 0 1 ca cc)
           (k6sRow5 cc && symQPair 0 1 ca cb)) := by
  decide

theorem k6Plain_moments {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    (k6Plain i0 i1 i2 i3).length = 6 ∧
    (∀ a, moment1 (k6Plain i0 i1 i2 i3) a = false) ∧
    (∀ a b, moment2 (k6Plain i0 i1 i2 i3) a b = qRank4 i0 i1 i2 i3 a b) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c → moment3 (k6Plain i0 i1 i2 i3) a b c = false) := by
  have hb := fun x => classify4_beq h01 h02 h03 h12 h13 h23 x
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    dsimp [k6Plain, moment1, unitVec, vxor]
    rw [ha0, ha1, ha2, ha3]
    exact k6Plain_m1_fin5 (classify4 i0 i1 i2 i3 a)
  · intro a b
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    rcases hb b with ⟨hb0, hb1, hb2, hb3⟩
    dsimp [k6Plain, moment2, unitVec, vxor, qRank4, qPair]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    exact k6Plain_m2_fin5 (classify4 i0 i1 i2 i3 a) (classify4 i0 i1 i2 i3 b)
  · intro a b c hab hbc hac
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    rcases hb b with ⟨hb0, hb1, hb2, hb3⟩
    rcases hb c with ⟨hc0, hc1, hc2, hc3⟩
    dsimp [k6Plain, moment3, unitVec, vxor]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
    exact k6Plain_m3_fin5 _ _ _
      (classify4_ne hab) (classify4_ne hbc) (classify4_ne hac)

/-- Support indicator vector sigma = e_{i0} XOR e_{i1} XOR e_{i2} XOR e_{i3}. -/
def sigma4 {n : Nat} (i0 i1 i2 i3 : Fin n) : Vec n :=
  vxor (vxor (unitVec n i0) (unitVec n i1)) (vxor (unitVec n i2) (unitVec n i3))

theorem k6Sigma_moments {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    (k6Sigma i0 i1 i2 i3).length = 6 ∧
    (∀ a, moment1 (k6Sigma i0 i1 i2 i3) a = false) ∧
    (∀ a b, moment2 (k6Sigma i0 i1 i2 i3) a b = qRank4 i0 i1 i2 i3 a b) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      moment3 (k6Sigma i0 i1 i2 i3) a b c =
        wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c) := by
  have hb := fun x => classify4_beq h01 h02 h03 h12 h13 h23 x
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    dsimp [k6Sigma, moment1, vzero, unitVec, vxor]
    rw [ha0, ha1, ha2, ha3]
    exact k6Sigma_m1_fin5 (classify4 i0 i1 i2 i3 a)
  · intro a b
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    rcases hb b with ⟨hb0, hb1, hb2, hb3⟩
    dsimp [k6Sigma, moment2, vzero, unitVec, vxor, qRank4, qPair]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    exact k6Sigma_m2_fin5 (classify4 i0 i1 i2 i3 a) (classify4 i0 i1 i2 i3 b)
  · intro a b c hab hbc hac
    rcases hb a with ⟨ha0, ha1, ha2, ha3⟩
    rcases hb b with ⟨hb0, hb1, hb2, hb3⟩
    rcases hb c with ⟨hc0, hc1, hc2, hc3⟩
    dsimp [k6Sigma, moment3, vzero, unitVec, vxor, wedge12, sigma4, qPair]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
    exact k6Sigma_m3_fin5 _ _ _
      (classify4_ne hab) (classify4_ne hbc) (classify4_ne hac)

/-- Constructive Rank-4 Bucket-Splice (plain or sigma-twisted). -/
def bucketSpliceRank4 {n : Nat} (withSigma : Bool) (i0 i1 i2 i3 : Fin n)
    (A B : List (Vec n)) (target : Vec n) : List (Vec n) :=
  gadgetSplice A B (if withSigma then k6Sigma i0 i1 i2 i3 else k6Plain i0 i1 i2 i3) target

/-- Theorem (Constructive All-n Rank-4 Bucket-Splice, +2 Parity Overhead):
    For ALL n, any pairwise distinct i0, i1, i2, i3 : Fin n, any even-length A, B
    with M_1 = 0 and M_2 = Q_{i0,i1} XOR Q_{i2,i3}, and any target : Vec n:
    bucketSpliceRank4 has exact even length |A| + |B| + 2, M_1 = 0, M_2 = qRank4,
    and exact cubic moment M_3(A) XOR M_3(B) XOR (target ∧ qRank4)
    (plus sigma4 ∧ Q_{i0,i1} when withSigma = true) on all distinct triples. -/
theorem bucket_splice_rank4_all_n {n : Nat} (withSigma : Bool) {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (A B : List (Vec n)) (target : Vec n)
    (hAev : A.length % 2 = 0) (hBev : B.length % 2 = 0)
    (hAm1 : ∀ a, moment1 A a = false) (hBm1 : ∀ a, moment1 B a = false)
    (hAm2 : ∀ a b, moment2 A a b = qRank4 i0 i1 i2 i3 a b)
    (hBm2 : ∀ a b, moment2 B a b = qRank4 i0 i1 i2 i3 a b) :
    (bucketSpliceRank4 withSigma i0 i1 i2 i3 A B target).length = A.length + B.length + 2 ∧
    (bucketSpliceRank4 withSigma i0 i1 i2 i3 A B target).length % 2 = 0 ∧
    (∀ a, moment1 (bucketSpliceRank4 withSigma i0 i1 i2 i3 A B target) a = false) ∧
    (∀ a b, moment2 (bucketSpliceRank4 withSigma i0 i1 i2 i3 A B target) a b =
      qRank4 i0 i1 i2 i3 a b) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      moment3 (bucketSpliceRank4 withSigma i0 i1 i2 i3 A B target) a b c =
        xor (moment3 A a b c)
            (xor (moment3 B a b c)
                 (xor (if withSigma then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c else false)
                      (wedge12 target (qRank4 i0 i1 i2 i3) a b c)))) := by
  have hA_ge2 : 2 ≤ A.length := by
    have hnz : moment2 A i0 i1 = true := by rw [hAm2 i0 i1, qRank4_i0_i1 h02 h03]
    rcases even_nonzero_moment2_ge2 A i0 i1 hAev hnz with ⟨_, _, _, rfl⟩
    dsimp [List.length]; omega
  have hB_ge1 : 1 ≤ B.length := by
    have hnz : moment2 B i0 i1 = true := by rw [hBm2 i0 i1, qRank4_i0_i1 h02 h03]
    rcases even_nonzero_moment2_ge2 B i0 i1 hBev hnz with ⟨_, _, _, rfl⟩
    dsimp [List.length]; omega
  cases withSigma with
  | false =>
      rcases k6Plain_moments h01 h02 h03 h12 h13 h23 with ⟨hkLen, hk1, hk2, hk3⟩
      rcases general_gadget_splice (qRank4 i0 i1 i2 i3) A B (k6Plain i0 i1 i2 i3) target
        hA_ge2 hB_ge1 (by omega) hAev hBev (by omega) hAm1 hBm1 hk1 hAm2 hBm2 hk2 with
        ⟨hlen, hev, hm1, hm2, hm3⟩
      dsimp [bucketSpliceRank4]
      refine ⟨by omega, hev, hm1, hm2, ?_⟩
      intro a b c hab hbc hac
      rw [hm3 a b c, hk3 a b c hab hbc hac]
  | true =>
      rcases k6Sigma_moments h01 h02 h03 h12 h13 h23 with ⟨hkLen, hk1, hk2, hk3⟩
      rcases general_gadget_splice (qRank4 i0 i1 i2 i3) A B (k6Sigma i0 i1 i2 i3) target
        hA_ge2 hB_ge1 (by omega) hAev hBev (by omega) hAm1 hBm1 hk1 hAm2 hBm2 hk2 with
        ⟨hlen, hev, hm1, hm2, hm3⟩
      dsimp [bucketSpliceRank4]
      refine ⟨by omega, hev, hm1, hm2, ?_⟩
      intro a b c hab hbc hac
      rw [hm3 a b c, hk3 a b c hab hbc hac]

end SeamIsotropy
