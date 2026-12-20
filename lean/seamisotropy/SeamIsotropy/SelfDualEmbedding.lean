/-
  SeamIsotropy.SelfDualEmbedding — Constructive Grand Self-Dual Code Embedding Theorem
  (Theorem 2) for all n >= 1 and all defects k >= 0, including the k = 0 OP5
  characterization, all-ones radical & puncture independence, decomposable-code
  degeneracy, and automatic d(C) >= 4 for minimal/reduced parity sets.

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian

namespace SeamIsotropy

/-! ### 1. Row-span algebra, self-orthogonality, and constructive full-rank solver -/

/-- Linear combination of the rows of G with coefficient vector c. -/
def rowCombo {k m : Nat} (G : Mat k m) (c : Vec k) : Vec m :=
  matVecMul (matTrans G) c

theorem rowCombo_zero {k m : Nat} (G : Mat k m) :
    rowCombo G (vzero k) = vzero m :=
  matVecMul_zero (matTrans G)

theorem rowCombo_vxor {k m : Nat} (G : Mat k m) (c d : Vec k) :
    rowCombo G (vxor c d) = vxor (rowCombo G c) (rowCombo G d) :=
  matVecMul_vxor (matTrans G) c d

theorem rowCombo_unit {k m : Nat} (G : Mat k m) (i : Fin k) :
    rowCombo G (unitVec k i) = G i := by
  funext j
  dsimp [rowCombo, matVecMul, matTrans, unitVec]
  exact xorFin_delta_right i (fun r => G r j)

theorem vdot_rowCombo_left {k m : Nat} (G : Mat k m) (c : Vec k) (w : Vec m) :
    vdot (rowCombo G c) w = vdot c (matVecMul G w) := by
  dsimp [vdot, rowCombo, matVecMul, matTrans]
  have hl : ∀ j : Fin m, (xorFin k (fun i => G i j && c i) && w j) =
      xorFin k (fun i => c i && (G i j && w j)) := by
    intro j
    rw [← xorFin_and_right]
    exact xorFin_congr k (fun i => by cases G i j <;> cases c i <;> cases w j <;> rfl)
  have hr : ∀ i : Fin k, (c i && xorFin m (fun j => G i j && w j)) =
      xorFin m (fun j => c i && (G i j && w j)) := by
    intro i; rw [← xorFin_and_left]
  rw [xorFin_congr m hl, xorFin_swap, xorFin_congr k (fun i => (hr i).symm)]

/-- A generator matrix G is self-orthogonal iff all pairwise row inner products vanish. -/
def IsSelfOrthogonal {k m : Nat} (G : Mat k m) : Prop :=
  ∀ i j : Fin k, vdot (G i) (G j) = false

theorem self_orth_rowCombo {k m : Nat} {G : Mat k m} (hso : IsSelfOrthogonal G)
    (c d : Vec k) : vdot (rowCombo G c) (rowCombo G d) = false := by
  rw [vdot_rowCombo_left]
  dsimp [vdot]
  have hz : ∀ i : Fin k, (c i && matVecMul G (rowCombo G d) i) = false := by
    intro i
    have hrow : matVecMul G (rowCombo G d) i = false := by
      have h1 : matVecMul G (rowCombo G d) i = vdot (G i) (rowCombo G d) := rfl
      rw [h1, vdot_comm, vdot_rowCombo_left]
      dsimp [vdot]
      have h2 : ∀ j : Fin k, (d j && matVecMul G (G i) j) = false := by
        intro j
        have h3 : matVecMul G (G i) j = vdot (G j) (G i) := rfl
        rw [h3, hso j i, Bool.and_false]
      rw [xorFin_congr k h2, xorFin_false]
    rw [hrow, Bool.and_false]
  rw [xorFin_congr k hz, xorFin_false]

theorem self_orth_ker {k m : Nat} {G : Mat k m} (hso : IsSelfOrthogonal G) (c : Vec k) :
    matVecMul G (rowCombo G c) = vzero k := by
  funext i
  have h1 : matVecMul G (rowCombo G c) i = vdot (rowCombo G (unitVec k i)) (rowCombo G c) := by
    rw [rowCombo_unit]; rfl
  rw [h1, self_orth_rowCombo hso]; rfl

theorem self_orth_vone_in_ker {k m : Nat} {G : Mat k m} (hso : IsSelfOrthogonal G) :
    matVecMul G (vone m) = vzero k := by
  funext i
  change vdot (G i) (vone m) = false
  rw [vdot_comm, vdot_one_left, ← vdot_self, hso i i]

/-- Minimum dual distance at least 4: every nonzero vector in ker(G) has weight >= 4. -/
def HasMinDualDistGe4 {k m : Nat} (G : Mat k m) : Prop :=
  ∀ x : Vec m, matVecMul G x = vzero k → x ≠ vzero m → 4 ≤ vweight x

theorem xorFin_cast {a b : Nat} (h : a = b) (f : Fin a → Bool) :
    xorFin a f = xorFin b (fun j => f ⟨j.1, by omega⟩) := by
  subst h; rfl

theorem xorFin_eq_zero_of_len_zero {k : Nat} (hk : k = 0) (f : Fin k → Bool) :
    xorFin k f = false := by
  subst hk; rfl

/-- Constructive solver for an r x m matrix with r = m and trivial kernel. -/
theorem solve_rect_full_rank {r m : Nat} (B : Mat r m) (hrm : r = m)
    (hker : ∀ x : Vec m, matVecMul B x = vzero r → x = vzero m) (y : Vec r) :
    ∃ c : Vec m, matVecMul B c = y := by
  let By : Mat r (m + 1) := fun i j =>
    if h : j.1 < m then B i ⟨j.1, h⟩ else y i
  have hrk : matRank By ≤ r := matRank_le_rows By
  have hrn : matRank By + matNullity By = m + 1 := (rank_nullity_rect By).1
  let kc := rref_kernel_basis By
  have hfree_eq : kc.free = matNullity By := rfl
  have hfree_pos : 0 < kc.free := by omega
  let j0 : Fin kc.free := ⟨0, hfree_pos⟩
  let z : Vec (m + 1) := fun a => kc.basis a j0
  have hz_ker : matVecMul By z = vzero r := by
    funext i
    have h := congrFun (congrFun kc.kernel_sound i) j0
    exact h
  have hz_nz : z (kc.freeCols j0) = true := by
    dsimp [z]; rw [kc.basis_free_diag, beqFin_self]
  let c : Vec m := fun a => z ⟨a.1, Nat.lt_succ_of_lt a.2⟩
  let zm : Bool := z ⟨m, Nat.lt_succ_self m⟩
  have hsplit : ∀ i : Fin r, xor (matVecMul B c i) (y i && zm) = false := by
    intro i
    have hi := congrFun hz_ker i
    dsimp [matVecMul, By, vzero] at hi
    dsimp [xorFin] at hi
    have hlt_false : ¬ (m < m) := by omega
    rw [dite_eq_right hlt_false] at hi
    have hlow : xorFin m (fun a : Fin m =>
        (if a.1 < m then B i a else y i) && z ⟨a.1, Nat.lt_succ_of_lt a.2⟩) =
        matVecMul B c i := by
      dsimp [matVecMul, c]
      apply xorFin_congr m
      intro a
      simp only [a.2, ite_true]
    rw [hlow] at hi
    exact hi
  cases hzm : zm with
  | false =>
      have hBc : matVecMul B c = vzero r := by
        funext i
        have hi := hsplit i
        rw [hzm, Bool.and_false, Bool.xor_false] at hi
        exact hi
      have hc0 : c = vzero m := hker c hBc
      have hz0 : z = vzero (m + 1) := by
        funext ⟨a, ha⟩
        by_cases hlt : a < m
        · exact congrFun hc0 ⟨a, hlt⟩
        · have heq : a = m := by omega
          subst heq; exact hzm
      rw [hz0] at hz_nz; cases hz_nz
  | true =>
      refine ⟨c, ?_⟩
      funext i
      have hi := hsplit i
      rw [hzm, Bool.and_true] at hi
      cases hb : matVecMul B c i <;> cases hy : y i <;>
        rw [hb, hy] at hi <;> first | rfl | cases hi

/-- Constructive kernel witness for a matrix with positive nullity. -/
theorem exists_nonzero_ker {m n : Nat} (A : Mat m n) (hpos : 0 < matNullity A) :
    ∃ x : Vec n, matVecMul A x = vzero m ∧ x ≠ vzero n := by
  let kc := rref_kernel_basis A
  have hfree : 0 < kc.free := hpos
  let j0 : Fin kc.free := ⟨0, hfree⟩
  let x : Vec n := fun a => kc.basis a j0
  refine ⟨x, ?_, ?_⟩
  · funext i; exact congrFun (congrFun kc.kernel_sound i) j0
  · intro hx0
    have h1 : x (kc.freeCols j0) = true := by
      dsimp [x]; rw [kc.basis_free_diag, beqFin_self]
    rw [hx0] at h1; cases h1

theorem kernel_trivial_of_nullity_zero {m n : Nat} (A : Mat m n) (h0 : matNullity A = 0)
    (x : Vec n) (hx : matVecMul A x = vzero m) : x = vzero n := by
  let kc := rref_kernel_basis A
  have hfree : kc.free = 0 := h0
  have hrec := kc.kernel_complete x hx
  funext i
  rw [← congrFun hrec i]
  dsimp [matVecMul, vzero]
  exact xorFin_eq_zero_of_len_zero hfree _

/-! ### 2. Binary [2m, m] Self-Dual Codes and Canonical Trilinear Form -/

/-- A binary [2m, m] self-dual code given by a full-rank self-orthogonal generator matrix G. -/
structure SelfDualCode (m : Nat) where
  G : Mat m (2 * m)
  self_orth : IsSelfOrthogonal G
  full_rank : matRank G = m

/-- Minimum distance >= 4 for a self-dual code (equivalent to dual distance >= 4). -/
def SelfDualCode.HasMinDistGe4 {m : Nat} (C : SelfDualCode m) : Prop :=
  HasMinDualDistGe4 C.G

theorem self_dual_rowCombo_inj {m : Nat} (C : SelfDualCode m) {c : Vec m}
    (hc : rowCombo C.G c = vzero (2 * m)) : c = vzero m := by
  have hrk : matRank (matTrans C.G) = m := by rw [matRank_trans, C.full_rank]
  have hrn : matRank (matTrans C.G) + matNullity (matTrans C.G) = m :=
    (rank_nullity_rect (matTrans C.G)).1
  have hnull : matNullity (matTrans C.G) = 0 := by omega
  exact kernel_trivial_of_nullity_zero (matTrans C.G) hnull c hc

theorem self_dual_rowSpan_eq_ker {m : Nat} (C : SelfDualCode m) (v : Vec (2 * m))
    (hv : matVecMul C.G v = vzero m) : ∃ c : Vec m, rowCombo C.G c = v := by
  let kc := rref_kernel_basis C.G
  have hrn : matRank C.G + matNullity C.G = 2 * m := (rank_nullity_rect C.G).1
  have hfree_eq : kc.free = m := by
    have hr := C.full_rank
    change matNullity C.G = m; omega
  let B : Mat kc.free m := matMulRect kc.coord (matTrans C.G)
  have hB_ker : ∀ c : Vec m, matVecMul B c = vzero kc.free → c = vzero m := by
    intro c hBc
    have hrc_ker : matVecMul C.G (rowCombo C.G c) = vzero m := self_orth_ker C.self_orth c
    have hrec := kc.kernel_complete (rowCombo C.G c) hrc_ker
    have hcomb : matVecMul kc.coord (rowCombo C.G c) = matVecMul B c := by
      dsimp [B, rowCombo]; rw [matMulRect_vec]
    rw [hcomb, hBc, matVecMul_zero] at hrec
    exact self_dual_rowCombo_inj C hrec.symm
  rcases solve_rect_full_rank B hfree_eq hB_ker (matVecMul kc.coord v) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hrc_ker : matVecMul C.G (rowCombo C.G c) = vzero m := self_orth_ker C.self_orth c
  have h1 := kc.kernel_complete (rowCombo C.G c) hrc_ker
  have h2 := kc.kernel_complete v hv
  have hcomb : matVecMul kc.coord (rowCombo C.G c) = matVecMul B c := by
    dsimp [B, rowCombo]; rw [matMulRect_vec]
  rw [← h1, ← h2, hcomb, hc]

theorem self_dual_contains_vone {m : Nat} (C : SelfDualCode m) :
    ∃ c1 : Vec m, rowCombo C.G c1 = vone (2 * m) :=
  self_dual_rowSpan_eq_ker C (vone (2 * m)) (self_orth_vone_in_ker C.self_orth)

theorem self_dual_min_dist_codeword {m : Nat} (C : SelfDualCode m)
    (hd4 : C.HasMinDistGe4) {c : Vec m} (hc : c ≠ vzero m) :
    4 ≤ vweight (rowCombo C.G c) := by
  apply hd4 (rowCombo C.G c) (self_orth_ker C.self_orth c)
  intro h0; exact hc (self_dual_rowCombo_inj C h0)

/-- The canonical alternating trilinear form T_C on a code with generator G. -/
def codeForm {k m : Nat} (G : Mat k m) (a b c : Vec k) : Bool :=
  vtriple (rowCombo G a) (rowCombo G b) (rowCombo G c)

/-- All-ones always lies in the radical of T_C for any self-dual code C. -/
theorem all_ones_in_radical {m : Nat} (C : SelfDualCode m) {c1 : Vec m}
    (hc1 : rowCombo C.G c1 = vone (2 * m)) (u v : Vec m) :
    codeForm C.G c1 u v = false := by
  dsimp [codeForm]
  rw [hc1, vtriple_one_left]
  exact self_orth_rowCombo C.self_orth u v

theorem codeForm_shift_c1 {m : Nat} (C : SelfDualCode m) {c1 : Vec m}
    (hc1 : rowCombo C.G c1 = vone (2 * m)) (a b c : Vec m) :
    codeForm C.G (vxor a c1) b c = codeForm C.G a b c := by
  dsimp [codeForm]
  rw [rowCombo_vxor, vtriple_vxor_left, hc1, vtriple_one_left,
      self_orth_rowCombo C.self_orth b c, Bool.xor_false]

/-- Puncturing a vector of length k + 1 at coordinate p. -/
def punctureVec {k : Nat} (p : Fin (k + 1)) (v : Vec (k + 1)) : Vec k :=
  fun j => v (skipFin p j)

/-- Canonical puncture independence: for any coordinate p, every u in C has a
    representative u' in {u, u + 1} vanishing at p, and T_C equals the punctured
    triple product on those representatives, independent of p. -/
theorem canonical_quotient_puncture_independent {k : Nat} (C : SelfDualCode (k + 1))
    {c1 : Vec (k + 1)} (hc1 : rowCombo C.G c1 = vone (2 * (k + 1)))
    (p : Fin (2 * (k + 1))) (a b c : Vec (k + 1)) :
    let rep : Vec (k + 1) → Vec (k + 1) :=
      fun u => if rowCombo C.G u p then vxor u c1 else u
    (rowCombo C.G (rep a) p = false ∧
     rowCombo C.G (rep b) p = false ∧
     rowCombo C.G (rep c) p = false) ∧
    codeForm C.G a b c =
      vtriple (punctureVec (⟨p.1, by omega⟩ : Fin ((2 * k + 1) + 1))
                (fun j => rowCombo C.G (rep a) ⟨j.1, by omega⟩))
              (punctureVec (⟨p.1, by omega⟩ : Fin ((2 * k + 1) + 1))
                (fun j => rowCombo C.G (rep b) ⟨j.1, by omega⟩))
              (punctureVec (⟨p.1, by omega⟩ : Fin ((2 * k + 1) + 1))
                (fun j => rowCombo C.G (rep c) ⟨j.1, by omega⟩)) := by
  intro rep
  have hrep_vanish : ∀ u, rowCombo C.G (rep u) p = false := by
    intro u; dsimp [rep]
    cases hu : rowCombo C.G u p with
    | false => exact hu
    | true =>
        simp only [ite_true]
        rw [rowCombo_vxor]
        dsimp [vxor]
        rw [hu, hc1]; rfl
  have hrep_form : codeForm C.G (rep a) (rep b) (rep c) = codeForm C.G a b c := by
    have h1 : ∀ u v w, codeForm C.G (rep u) v w = codeForm C.G u v w := by
      intro u v w; dsimp [rep]
      cases rowCombo C.G u p
      · rfl
      · exact codeForm_shift_c1 C hc1 u v w
    calc codeForm C.G (rep a) (rep b) (rep c)
        = codeForm C.G a (rep b) (rep c) := h1 a (rep b) (rep c)
      _ = codeForm C.G (rep b) a (rep c) := vtriple_symm_12 _ _ _
      _ = codeForm C.G b a (rep c) := h1 b a (rep c)
      _ = codeForm C.G a b (rep c) := vtriple_symm_12 _ _ _
      _ = codeForm C.G a (rep c) b := vtriple_symm_23 _ _ _
      _ = codeForm C.G (rep c) a b := vtriple_symm_12 _ _ _
      _ = codeForm C.G c a b := h1 c a b
      _ = codeForm C.G a c b := vtriple_symm_12 _ _ _
      _ = codeForm C.G a b c := vtriple_symm_23 _ _ _
  refine ⟨⟨hrep_vanish a, hrep_vanish b, hrep_vanish c⟩, ?_⟩
  rw [← hrep_form]
  dsimp [codeForm, vtriple, punctureVec]
  rw [xorFin_cast (show 2 * (k + 1) = (2 * k + 1) + 1 by omega),
      xorFin_skip (2 * k + 1) ⟨p.1, by omega⟩]
  have hp_a : rowCombo C.G (rep a) ⟨p.1, by omega⟩ = false := hrep_vanish a
  rw [hp_a, Bool.false_and, Bool.false_and, Bool.false_xor]
  rfl

/-- Direct-sum block-diagonal generator matrix of two self-dual codes. -/
def blockDiagMat {m1 m2 : Nat} (G1 : Mat m1 (2 * m1)) (G2 : Mat m2 (2 * m2)) :
    Mat (m1 + m2) (2 * m1 + 2 * m2) :=
  fun i j =>
    if hi : i.1 < m1 then
      if hj : j.1 < 2 * m1 then G1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else false
    else
      if hj : j.1 < 2 * m1 then false else G2 ⟨i.1 - m1, by omega⟩ ⟨j.1 - 2 * m1, by omega⟩

/-- Every decomposable self-dual code C1 (+) C2 (m1, m2 >= 1) has a nontrivial
    radical element (0, 1_{C2}) outside {0, 1_{C1 (+) C2}}, so its quotient form
    is always degenerate. -/
theorem decomposable_has_radical {m1 m2 : Nat} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (C1 : SelfDualCode m1) (C2 : SelfDualCode m2) :
    ∃ r : Vec (m1 + m2),
      rowCombo (blockDiagMat C1.G C2.G) r ≠ vzero (2 * m1 + 2 * m2) ∧
      rowCombo (blockDiagMat C1.G C2.G) r ≠ vone (2 * m1 + 2 * m2) ∧
      ∀ u v : Vec (m1 + m2), codeForm (blockDiagMat C1.G C2.G) r u v = false := by
  rcases self_dual_contains_vone C2 with ⟨c2, hc2⟩
  let r : Vec (m1 + m2) := fun i => if h : i.1 < m1 then false else c2 ⟨i.1 - m1, by omega⟩
  have hrc_split : ∀ (w : Vec (m1 + m2)) (j : Fin (2 * m1 + 2 * m2)),
      rowCombo (blockDiagMat C1.G C2.G) w j =
      if hj : j.1 < 2 * m1 then
        rowCombo C1.G (fun i => w ⟨i.1, by omega⟩) ⟨j.1, hj⟩
      else
        rowCombo C2.G (fun i => w ⟨m1 + i.1, by omega⟩) ⟨j.1 - 2 * m1, by omega⟩ := by
    intro w j
    have hsplit_xor : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
        xorFin (a + b) f = xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                               (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) := by
      intro a b
      induction b with
      | zero =>
          intro f; dsimp [xorFin]; rw [Bool.xor_false]
      | succ b ih =>
          intro f
          change xor (xorFin (a + b) (fun i => f ⟨i.1, by omega⟩)) (f ⟨a + b, by omega⟩) =
                 xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                     (xor (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) (f ⟨a + b, by omega⟩))
          rw [ih (fun i => f ⟨i.1, by omega⟩), Bool.xor_assoc]
    dsimp [rowCombo, matVecMul, matTrans]
    rw [hsplit_xor m1 m2]
    by_cases hj : j.1 < 2 * m1
    · rw [dite_eq_left hj]
      have hleft : ∀ i : Fin m1,
          (blockDiagMat C1.G C2.G ⟨i.1, by omega⟩ j && w ⟨i.1, by omega⟩) =
          (C1.G i ⟨j.1, hj⟩ && w ⟨i.1, by omega⟩) := by
        intro i; dsimp [blockDiagMat]; rw [dite_eq_left i.2, dite_eq_left hj]
      have hright : ∀ i : Fin m2,
          (blockDiagMat C1.G C2.G ⟨m1 + i.1, by omega⟩ j && w ⟨m1 + i.1, by omega⟩) = false := by
        intro i; dsimp [blockDiagMat]
        have hnot : ¬ (m1 + i.1 < m1) := by omega
        rw [dite_eq_right hnot, dite_eq_left hj, Bool.false_and]
      rw [xorFin_congr m1 hleft, xorFin_congr m2 hright, xorFin_false, Bool.xor_false]
    · rw [dite_eq_right hj]
      have hleft : ∀ i : Fin m1,
          (blockDiagMat C1.G C2.G ⟨i.1, by omega⟩ j && w ⟨i.1, by omega⟩) = false := by
        intro i; dsimp [blockDiagMat]; rw [dite_eq_left i.2, dite_eq_right hj, Bool.false_and]
      have hright : ∀ i : Fin m2,
          (blockDiagMat C1.G C2.G ⟨m1 + i.1, by omega⟩ j && w ⟨m1 + i.1, by omega⟩) =
          (C2.G i ⟨j.1 - 2 * m1, by omega⟩ && w ⟨m1 + i.1, by omega⟩) := by
        intro i; dsimp [blockDiagMat]
        have hnot : ¬ (m1 + i.1 < m1) := by omega
        rw [dite_eq_right hnot, dite_eq_right hj]
        have hsub : m1 + i.1 - m1 = i.1 := by omega
        have heq : (⟨m1 + i.1 - m1, by omega⟩ : Fin m2) = i := Fin.ext hsub
        rw [heq]
      rw [xorFin_congr m1 hleft, xorFin_false, Bool.false_xor, xorFin_congr m2 hright]
  have hr_eval : ∀ j : Fin (2 * m1 + 2 * m2),
      rowCombo (blockDiagMat C1.G C2.G) r j = if j.1 < 2 * m1 then false else true := by
    intro j
    rw [hrc_split r j]
    by_cases hj : j.1 < 2 * m1
    · rw [dite_eq_left hj]; simp only [hj, ite_true]
      have hz : (fun i : Fin m1 => r ⟨i.1, by omega⟩) = vzero m1 := by
        funext i; dsimp [r, vzero]; rw [dite_eq_left i.2]
      rw [hz, rowCombo_zero]; rfl
    · rw [dite_eq_right hj]; simp only [hj, ite_false]
      have hc : (fun i : Fin m2 => r ⟨m1 + i.1, by omega⟩) = c2 := by
        funext i; dsimp [r]
        have hnot : ¬ (m1 + i.1 < m1) := by omega
        rw [dite_eq_right hnot]
        have hsub : m1 + i.1 - m1 = i.1 := by omega
        have heq : (⟨m1 + i.1 - m1, by omega⟩ : Fin m2) = i := Fin.ext hsub
        rw [heq]
      rw [hc, hc2]; rfl
  refine ⟨r, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 ⟨2 * m1, by omega⟩
    rw [hr_eval ⟨2 * m1, by omega⟩] at h
    have hnot : ¬ (2 * m1 < 2 * m1) := by omega
    simp only [hnot, ite_false] at h; cases h
  · intro h1
    have h := congrFun h1 ⟨0, by omega⟩
    rw [hr_eval ⟨0, by omega⟩] at h
    have hlt : 0 < 2 * m1 := by omega
    simp only [hlt, ite_true] at h; cases h
  · intro u v
    dsimp [codeForm, vtriple]
    have hsplit_xor : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
        xorFin (a + b) f = xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                               (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) := by
      intro a b
      induction b with
      | zero => intro f; dsimp [xorFin]; rw [Bool.xor_false]
      | succ b ih =>
          intro f
          change xor (xorFin (a + b) (fun i => f ⟨i.1, by omega⟩)) (f ⟨a + b, by omega⟩) =
                 xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                     (xor (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) (f ⟨a + b, by omega⟩))
          rw [ih (fun i => f ⟨i.1, by omega⟩), Bool.xor_assoc]
    rw [hsplit_xor (2 * m1) (2 * m2)]
    have hl : ∀ j : Fin (2 * m1),
        (rowCombo (blockDiagMat C1.G C2.G) r ⟨j.1, by omega⟩ &&
         rowCombo (blockDiagMat C1.G C2.G) u ⟨j.1, by omega⟩ &&
         rowCombo (blockDiagMat C1.G C2.G) v ⟨j.1, by omega⟩) = false := by
      intro j; rw [hr_eval ⟨j.1, by omega⟩]
      have hlt : j.1 < 2 * m1 := j.2
      simp only [hlt, ite_true, Bool.false_and]
    have hr : ∀ j : Fin (2 * m2),
        (rowCombo (blockDiagMat C1.G C2.G) r ⟨2 * m1 + j.1, by omega⟩ &&
         rowCombo (blockDiagMat C1.G C2.G) u ⟨2 * m1 + j.1, by omega⟩ &&
         rowCombo (blockDiagMat C1.G C2.G) v ⟨2 * m1 + j.1, by omega⟩) =
        (rowCombo C2.G (fun i => u ⟨m1 + i.1, by omega⟩) j &&
         rowCombo C2.G (fun i => v ⟨m1 + i.1, by omega⟩) j) := by
      intro j
      rw [hr_eval ⟨2 * m1 + j.1, by omega⟩, hrc_split u ⟨2 * m1 + j.1, by omega⟩,
          hrc_split v ⟨2 * m1 + j.1, by omega⟩]
      have hnot : ¬ (2 * m1 + j.1 < 2 * m1) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot]
      simp only [hnot, ite_false, Bool.true_and]
      have hsub : 2 * m1 + j.1 - 2 * m1 = j.1 := by omega
      have heq : (⟨2 * m1 + j.1 - 2 * m1, by omega⟩ : Fin (2 * m2)) = j := Fin.ext hsub
      rw [heq]
    rw [xorFin_congr (2 * m1) hl, xorFin_false, Bool.false_xor, xorFin_congr (2 * m2) hr]
    exact self_orth_rowCombo C2.self_orth _ _

/-! ### 3. Bridging Parity Lists and Matrices -/

/-- Convert a matrix Y : Mat t n into a list of t vectors in F_2^n. -/
def matToList : {t n : Nat} → Mat t n → List (Vec n)
  | 0,     _, _ => []
  | t + 1, _, Y => Y ⟨t, Nat.lt_succ_self t⟩ ::
      matToList (fun (j : Fin t) => Y ⟨j.1, Nat.lt_succ_of_lt j.2⟩)

theorem matToList_length : {t n : Nat} → (Y : Mat t n) → (matToList Y).length = t
  | 0,     _, _ => rfl
  | t + 1, _, Y => by
      dsimp [matToList, List.length]
      rw [matToList_length]

theorem moment1_matToList : {t n : Nat} → (Y : Mat t n) → (a : Fin n) →
    moment1 (matToList Y) a = xorFin t (fun j => Y j a)
  | 0,     _, _, _ => rfl
  | t + 1, _, Y, a => by
      dsimp [matToList, moment1, xorFin]
      rw [moment1_matToList, Bool.xor_comm]

theorem moment2_matToList : {t n : Nat} → (Y : Mat t n) → (a b : Fin n) →
    moment2 (matToList Y) a b = xorFin t (fun j => Y j a && Y j b)
  | 0,     _, _, _, _ => rfl
  | t + 1, _, Y, a, b => by
      dsimp [matToList, moment2, xorFin]
      rw [moment2_matToList, Bool.xor_comm]

theorem moment3_matToList : {t n : Nat} → (Y : Mat t n) → (a b c : Fin n) →
    moment3 (matToList Y) a b c = xorFin t (fun j => Y j a && Y j b && Y j c)
  | 0,     _, _, _, _, _ => rfl
  | t + 1, _, Y, a, b, c => by
      dsimp [matToList, moment3, xorFin]
      rw [moment3_matToList, Bool.xor_comm]

/-- Convert a parity list S into its |S| x n parity matrix. -/
def listToMat {n : Nat} (S : List (Vec n)) : Mat S.length n :=
  fun j i => S[j.1] i

theorem xorFin_cons {k : Nat} (f : Fin (k + 1) → Bool) :
    xorFin (k + 1) f = xor (f ⟨0, Nat.zero_lt_succ k⟩)
                           (xorFin k (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
  rw [xorFin_skip k ⟨0, Nat.zero_lt_succ k⟩ f]
  congr 1

theorem moment1_eq_xorFin_listToMat {n : Nat} (S : List (Vec n)) (a : Fin n) :
    moment1 S a = xorFin S.length (fun j => listToMat S j a) := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment1]
      rw [ih, xorFin_cons]; rfl

theorem moment2_eq_xorFin_listToMat {n : Nat} (S : List (Vec n)) (a b : Fin n) :
    moment2 S a b = xorFin S.length (fun j => listToMat S j a && listToMat S j b) := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment2]
      rw [ih, xorFin_cons]; rfl

theorem moment3_eq_xorFin_listToMat {n : Nat} (S : List (Vec n)) (a b c : Fin n) :
    moment3 S a b c = xorFin S.length (fun j => listToMat S j a && listToMat S j b && listToMat S j c) := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment3]
      rw [ih, xorFin_cons]; rfl

/-- Trilinear extension of an Alt3Form T to arbitrary vectors x, y, z in F_2^n. -/
def Alt3Form.evalLin {n : Nat} (T : Alt3Form n) (x y z : Vec n) : Bool :=
  xorFin n (fun a => xorFin n (fun b => xorFin n (fun c => x a && y b && z c && T.eval a b c)))

/-- Non-degeneracy: T has trivial radical (nu(U_T) = n). -/
def IsNonDegenerate {n : Nat} (T : Alt3Form n) : Prop :=
  ∀ x : Vec n, x ≠ vzero n → ∃ y z : Vec n, T.evalLin x y z = true

theorem evalLin_from_parity_list {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (x y z : Vec n) :
    T.evalLin x y z =
      xorFin S.length (fun j => vdot (listToMat S j) x && vdot (listToMat S j) y && vdot (listToMat S j) z) := by
  dsimp [Alt3Form.evalLin]
  have h1 : ∀ a b c : Fin n,
      (x a && y b && z c && T.eval a b c) =
      xorFin S.length (fun j => (listToMat S j a && x a) && (listToMat S j b && y b) && (listToMat S j c && z c)) := by
    intro a b c
    rw [← hrep.2 a b c, moment3_eq_xorFin_listToMat, ← xorFin_and_left]
    apply xorFin_congr S.length
    intro j
    cases x a <;> cases y b <;> cases z c <;>
      cases listToMat S j a <;> cases listToMat S j b <;> cases listToMat S j c <;> rfl
  have h2 : ∀ a b : Fin n,
      xorFin n (fun c => x a && y b && z c && T.eval a b c) =
      xorFin S.length (fun j => (listToMat S j a && x a) && (listToMat S j b && y b) && vdot (listToMat S j) z) := by
    intro a b
    rw [xorFin_congr n (fun c => h1 a b c), xorFin_swap]
    apply xorFin_congr S.length
    intro j
    rw [xorFin_and_left]; rfl
  have h3 : ∀ a : Fin n,
      xorFin n (fun b => xorFin n (fun c => x a && y b && z c && T.eval a b c)) =
      xorFin S.length (fun j => (listToMat S j a && x a) && vdot (listToMat S j) y && vdot (listToMat S j) z) := by
    intro a
    rw [xorFin_congr n (fun b => h2 a b), xorFin_swap]
    apply xorFin_congr S.length
    intro j
    have hf : ∀ b : Fin n,
        ((listToMat S j a && x a) && (listToMat S j b && y b) && vdot (listToMat S j) z) =
        ((listToMat S j a && x a) && vdot (listToMat S j) z && (listToMat S j b && y b)) := by
      intro b; cases listToMat S j a <;> cases x a <;> cases listToMat S j b <;>
        cases y b <;> cases vdot (listToMat S j) z <;> rfl
    rw [xorFin_congr n hf, xorFin_and_left]
    dsimp [vdot]
    cases listToMat S j a <;> cases x a <;>
      cases xorFin n (fun i => listToMat S j i && y i) <;>
      cases xorFin n (fun i => listToMat S j i && z i) <;> rfl
  rw [xorFin_congr n h3, xorFin_swap]
  apply xorFin_congr S.length
  intro j
  have hf : ∀ a : Fin n,
      ((listToMat S j a && x a) && vdot (listToMat S j) y && vdot (listToMat S j) z) =
      ((listToMat S j a && x a) && (vdot (listToMat S j) y && vdot (listToMat S j) z)) := by
    intro a; exact Bool.and_assoc _ _ _
  rw [xorFin_congr n hf, xorFin_and_right, Bool.and_assoc]; rfl

theorem nondegenerate_full_col_rank {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (hnd : IsNonDegenerate T) :
    matRank (listToMat S) = n := by
  have hker0 : ∀ x : Vec n, matVecMul (listToMat S) x = vzero S.length → x = vzero n := by
    intro x hYx
    cases hv : vbeq x (vzero n) with
    | true => exact (vbeq_true_iff x (vzero n)).mp hv
    | false =>
        have hne : x ≠ vzero n := (vbeq_false_iff x (vzero n)).mp hv
        rcases hnd x hne with ⟨y, z, hyz⟩
        rw [evalLin_from_parity_list hrep] at hyz
        have hall : ∀ j : Fin S.length,
            (vdot (listToMat S j) x && vdot (listToMat S j) y && vdot (listToMat S j) z) = false := by
          intro j
          have hj : vdot (listToMat S j) x = false := congrFun hYx j
          rw [hj, Bool.false_and, Bool.false_and]
        rw [xorFin_congr S.length hall, xorFin_false] at hyz
        cases hyz
  have hnull0 : matNullity (listToMat S) = 0 := by
    cases hn : matNullity (listToMat S) with
    | zero => rfl
    | succ k =>
        have hpos : 0 < matNullity (listToMat S) := by omega
        rcases exists_nonzero_ker (listToMat S) hpos with ⟨x, hYx, hne⟩
        exact False.elim (hne (hker0 x hYx))
  have hrn := rank_nullity_rect (listToMat S)
  omega

/-! ### 4. Reduced & Minimal Parity Lists -/

/-- A parity list is reduced if every vector is nonzero and all entries are pairwise distinct. -/
def IsReducedParityList {n : Nat} (S : List (Vec n)) : Prop :=
  (∀ j : Fin S.length, S[j.1] ≠ vzero n) ∧
  (∀ j1 j2 : Fin S.length, j1 ≠ j2 → S[j1.1] ≠ S[j2.1])

/-- Remove the element at index idx from a list. -/
def removeAt {α : Type} : List α → Nat → List α
  | [],      _     => []
  | _ :: xs, 0     => xs
  | x :: xs, k + 1 => x :: removeAt xs k

theorem removeAt_length {α : Type} : (L : List α) → (k : Nat) → k < L.length →
    (removeAt L k).length + 1 = L.length
  | [],      _, hk => by cases hk
  | _ :: _,  0, _  => rfl
  | _ :: xs, k + 1, hk => by
      dsimp [removeAt, List.length]
      have ih := removeAt_length xs k (by dsimp [List.length] at hk; omega)
      omega

theorem moment1_removeAt {n : Nat} : (S : List (Vec n)) → (k : Nat) → (hk : k < S.length) →
    (a : Fin n) → moment1 (removeAt S k) a = xor (moment1 S a) (S[k] a)
  | [],      _, hk, _ => by cases hk
  | y :: ys, 0, _, a => by
      dsimp [removeAt, moment1]
      cases y a <;> cases moment1 ys a <;> rfl
  | y :: ys, k + 1, hk, a => by
      have hk' : k < ys.length := by dsimp [List.length] at hk; omega
      dsimp [removeAt, moment1]
      rw [moment1_removeAt ys k hk' a]
      change xor (y a) (xor (moment1 ys a) ((ys[k]'hk') a)) =
             xor (xor (y a) (moment1 ys a)) ((ys[k]'hk') a)
      cases y a <;> cases moment1 ys a <;> cases (ys[k]'hk') a <;> rfl

theorem moment2_removeAt {n : Nat} : (S : List (Vec n)) → (k : Nat) → (hk : k < S.length) →
    (a b : Fin n) → moment2 (removeAt S k) a b = xor (moment2 S a b) (S[k] a && S[k] b)
  | [],      _, hk, _, _ => by cases hk
  | y :: ys, 0, _, a, b => by
      dsimp [removeAt, moment2]
      cases y a && y b <;> cases moment2 ys a b <;> rfl
  | y :: ys, k + 1, hk, a, b => by
      have hk' : k < ys.length := by dsimp [List.length] at hk; omega
      dsimp [removeAt, moment2]
      rw [moment2_removeAt ys k hk' a b]
      change xor (y a && y b) (xor (moment2 ys a b) ((ys[k]'hk') a && (ys[k]'hk') b)) =
             xor (xor (y a && y b) (moment2 ys a b)) ((ys[k]'hk') a && (ys[k]'hk') b)
      cases y a && y b <;> cases moment2 ys a b <;> cases (ys[k]'hk') a && (ys[k]'hk') b <;> rfl

theorem moment3_removeAt {n : Nat} : (S : List (Vec n)) → (k : Nat) → (hk : k < S.length) →
    (a b c : Fin n) →
    moment3 (removeAt S k) a b c = xor (moment3 S a b c) (S[k] a && S[k] b && S[k] c)
  | [],      _, hk, _, _, _ => by cases hk
  | y :: ys, 0, _, a, b, c => by
      dsimp [removeAt, moment3]
      cases y a && y b && y c <;> cases moment3 ys a b c <;> rfl
  | y :: ys, k + 1, hk, a, b, c => by
      have hk' : k < ys.length := by dsimp [List.length] at hk; omega
      dsimp [removeAt, moment3]
      rw [moment3_removeAt ys k hk' a b c]
      change xor (y a && y b && y c) (xor (moment3 ys a b c) ((ys[k]'hk') a && (ys[k]'hk') b && (ys[k]'hk') c)) =
             xor (xor (y a && y b && y c) (moment3 ys a b c)) ((ys[k]'hk') a && (ys[k]'hk') b && (ys[k]'hk') c)
      cases y a && y b && y c <;> cases moment3 ys a b c <;>
        cases (ys[k]'hk') a && (ys[k]'hk') b && (ys[k]'hk') c <;> rfl

theorem removeAt_get_lt {α : Type} : (L : List α) → (i k : Nat) → (hi : i < k) → (hk : k < L.length) →
    (removeAt L k)[i]'(by have := removeAt_length L k hk; omega) = L[i]'(by omega)
  | [],      _, _, _, hk => by cases hk
  | _ :: _,  _, 0, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _,  0, _ + 1, _, _ => rfl
  | _ :: xs, i + 1, k + 1, hi, hk =>
      removeAt_get_lt xs i k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hk)

/-- Any minimum-length pure-cubic parity list for T is automatically reduced
    (nonzero and pairwise distinct). -/
theorem minimal_parity_list_is_reduced {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T)
    (hmin : ∀ S' : List (Vec n), RepresentsPureCubic S' T → S.length ≤ S'.length) :
    IsReducedParityList S := by
  constructor
  · intro j hj0
    let S' := removeAt S j.1
    have hrep' : RepresentsPureCubic S' T := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a; rw [moment1_removeAt S j.1 j.2 a, hrep.1.1 a, hj0]; rfl
      · intro a b; rw [moment2_removeAt S j.1 j.2 a b, hrep.1.2 a b, hj0]; rfl
      · intro a b c
        rw [moment3_removeAt S j.1 j.2 a b c, hrep.2 a b c, hj0]
        dsimp [vzero]; rw [Bool.false_and, Bool.false_and, Bool.xor_false]
    have hle : S.length ≤ (removeAt S j.1).length := hmin S' hrep'
    have hlen := removeAt_length S j.1 j.2
    omega
  · intro j1 j2 hne heq
    -- WLOG order the two distinct indices as lo < hi.
    have hpair : ∀ lo hi : Fin S.length, lo.1 < hi.1 → S[lo.1] = S[hi.1] → False := by
      intro lo hi hlt hsame
      let S1 := removeAt S hi.1
      have hlen1 : S1.length + 1 = S.length := removeAt_length S hi.1 hi.2
      have hlo_lt : lo.1 < S1.length := by omega
      let S2 := removeAt S1 lo.1
      have hlen2 : S2.length + 1 = S1.length := removeAt_length S1 lo.1 hlo_lt
      have hget : S1[lo.1]'hlo_lt = S[lo.1] := removeAt_get_lt S lo.1 hi.1 hlt hi.2
      have hrep2 : RepresentsPureCubic S2 T := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a
          rw [moment1_removeAt S1 lo.1 hlo_lt a, moment1_removeAt S hi.1 hi.2 a,
              hget, hsame, hrep.1.1 a, Bool.false_xor]
          cases S[hi.1] a <;> rfl
        · intro a b
          rw [moment2_removeAt S1 lo.1 hlo_lt a b, moment2_removeAt S hi.1 hi.2 a b,
              hget, hsame, hrep.1.2 a b, Bool.false_xor]
          cases S[hi.1] a && S[hi.1] b <;> rfl
        · intro a b c
          rw [moment3_removeAt S1 lo.1 hlo_lt a b c, moment3_removeAt S hi.1 hi.2 a b c,
              hget, hsame, hrep.2 a b c]
          cases T.eval a b c <;> cases S[hi.1] a && S[hi.1] b && S[hi.1] c <;> rfl
      have hle := hmin S2 hrep2
      omega
    by_cases hlt : j1.1 < j2.1
    · exact hpair j1 j2 hlt heq
    · have hgt : j2.1 < j1.1 := by
        have hval : j1.1 ≠ j2.1 := fun h => hne (Fin.ext h)
        omega
      exact hpair j2 j1 hgt heq.symm

/-! ### 5. Constructive Lagrangian Extension (Self-Orthogonal -> Self-Dual) -/

/-- Append a single row v to an r x m matrix D. -/
def appendRow {r m : Nat} (D : Mat r m) (v : Vec m) : Mat (r + 1) m :=
  fun i j => if h : i.1 < r then D ⟨i.1, h⟩ j else v j

theorem ker_appendRow_sub {r m : Nat} (D : Mat r m) (v : Vec m) (x : Vec m)
    (hx : matVecMul (appendRow D v) x = vzero (r + 1)) :
    matVecMul D x = vzero r := by
  funext i
  have h := congrFun hx ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  dsimp [matVecMul, appendRow, vzero] at h ⊢
  have heq : ∀ j : Fin m,
      ((if i.1 < r then D i j else v j) && x j) = (D i j && x j) := by
    intro j; simp only [i.2, ite_true]
  rw [xorFin_congr m heq] at h
  exact h

theorem matRank_le_appendRow {r m : Nat} (D : Mat r m) (v : Vec m) :
    matRank D ≤ matRank (appendRow D v) :=
  rank_le_of_kernel_sub D (appendRow D v) (ker_appendRow_sub D v)

/-- If adding row v to a full-row-rank matrix D does not increase the rank, then
    v is constructively a linear combination of the rows of D. -/
theorem in_rowSpan_of_rank_eq {r m : Nat} (D : Mat r m) (v : Vec m)
    (hrk : matRank D = r) (hneq : matRank (appendRow D v) ≠ r + 1) :
    ∃ c : Vec r, rowCombo D c = v := by
  have hle1 : matRank (appendRow D v) ≤ r + 1 := matRank_le_rows (appendRow D v)
  have hge := matRank_le_appendRow D v
  have heq : matRank (appendRow D v) = r := by omega
  have hrkT : matRank (matTrans (appendRow D v)) = r := by rw [matRank_trans, heq]
  have hrnT := (rank_nullity_rect (matTrans (appendRow D v))).1
  have hpos : 0 < matNullity (matTrans (appendRow D v)) := by omega
  rcases exists_nonzero_ker (matTrans (appendRow D v)) hpos with ⟨z, hz, hznz⟩
  let c : Vec r := fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let zr : Bool := z ⟨r, Nat.lt_succ_self r⟩
  have hcomb : ∀ j : Fin m, xor (rowCombo D c j) (v j && zr) = false := by
    intro j
    have hj := congrFun hz j
    dsimp [matVecMul, matTrans, appendRow, vzero] at hj
    dsimp [xorFin] at hj
    have hnot : ¬ (r < r) := by omega
    rw [dite_eq_right hnot] at hj
    have hlow : xorFin r (fun i : Fin r =>
        (if i.1 < r then D i j else v j) && z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        rowCombo D c j := by
      dsimp [rowCombo, matVecMul, matTrans, c]
      apply xorFin_congr r
      intro i; simp only [i.2, ite_true]
    rw [hlow] at hj
    exact hj
  cases hzr : zr with
  | false =>
      have hrc0 : rowCombo D c = vzero m := by
        funext j
        have hj := hcomb j
        rw [hzr, Bool.and_false, Bool.xor_false] at hj
        exact hj
      have hrkDT : matRank (matTrans D) = r := by rw [matRank_trans, hrk]
      have hrnDT := (rank_nullity_rect (matTrans D)).1
      have hnull0 : matNullity (matTrans D) = 0 := by omega
      have hc0 : c = vzero r := kernel_trivial_of_nullity_zero (matTrans D) hnull0 c hrc0
      have hz0 : z = vzero (r + 1) := by
        funext ⟨i, hi⟩
        by_cases hlt : i < r
        · exact congrFun hc0 ⟨i, hlt⟩
        · have heqi : i = r := by omega
          subst heqi; exact hzr
      exact False.elim (hznz hz0)
  | true =>
      refine ⟨c, ?_⟩
      funext j
      have hj := hcomb j
      rw [hzr, Bool.and_true] at hj
      cases hb : rowCombo D c j <;> cases hv : v j <;>
        rw [hb, hv] at hj <;> first | rfl | cases hj

/-- Constructive computable coefficient extraction when matRank (appendRow D v) != r + 1. -/
def coeffInRowSpan {r m : Nat} (D : Mat r m) (v : Vec m) : Vec r :=
  let kc := rref_kernel_basis (matTrans (appendRow D v))
  if h : 0 < kc.free then
    fun i => kc.basis ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨0, h⟩
  else
    vzero r

theorem coeffInRowSpan_sound {r m : Nat} (D : Mat r m) (v : Vec m)
    (hrk : matRank D = r) (hneq : matRank (appendRow D v) ≠ r + 1) :
    rowCombo D (coeffInRowSpan D v) = v := by
  have hle1 : matRank (appendRow D v) ≤ r + 1 := matRank_le_rows (appendRow D v)
  have hge := matRank_le_appendRow D v
  have heq : matRank (appendRow D v) = r := by omega
  have hrkT : matRank (matTrans (appendRow D v)) = r := by rw [matRank_trans, heq]
  have hrnT := (rank_nullity_rect (matTrans (appendRow D v))).1
  let kc := rref_kernel_basis (matTrans (appendRow D v))
  have hpos : 0 < kc.free := by change 0 < matNullity (matTrans (appendRow D v)); omega
  let z : Vec (r + 1) := fun i => kc.basis i ⟨0, hpos⟩
  have hz : matVecMul (matTrans (appendRow D v)) z = vzero m := by
    funext j; exact congrFun (congrFun kc.kernel_sound j) ⟨0, hpos⟩
  have hznz : z ≠ vzero (r + 1) := by
    intro h0
    have h1 : z (kc.freeCols ⟨0, hpos⟩) = true := by
      dsimp [z]; rw [kc.basis_free_diag, beqFin_self]
    rw [h0] at h1; cases h1
  let c : Vec r := fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let zr : Bool := z ⟨r, Nat.lt_succ_self r⟩
  have hcoef : coeffInRowSpan D v = c := by
    dsimp [coeffInRowSpan, c, z]; rw [dite_eq_left hpos]
  rw [hcoef]
  have hcomb : ∀ j : Fin m, xor (rowCombo D c j) (v j && zr) = false := by
    intro j
    have hj := congrFun hz j
    dsimp [matVecMul, matTrans, appendRow, vzero] at hj
    dsimp [xorFin] at hj
    have hnot : ¬ (r < r) := by omega
    rw [dite_eq_right hnot] at hj
    have hlow : xorFin r (fun i : Fin r =>
        (if i.1 < r then D i j else v j) && z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        rowCombo D c j := by
      dsimp [rowCombo, matVecMul, matTrans, c]
      apply xorFin_congr r
      intro i; simp only [i.2, ite_true]
    rw [hlow] at hj
    exact hj
  cases hzr : zr with
  | false =>
      have hrc0 : rowCombo D c = vzero m := by
        funext j; have hj := hcomb j
        rw [hzr, Bool.and_false, Bool.xor_false] at hj; exact hj
      have hrkDT : matRank (matTrans D) = r := by rw [matRank_trans, hrk]
      have hrnDT := (rank_nullity_rect (matTrans D)).1
      have hnull0 : matNullity (matTrans D) = 0 := by omega
      have hc0 : c = vzero r := kernel_trivial_of_nullity_zero (matTrans D) hnull0 c hrc0
      have hz0 : z = vzero (r + 1) := by
        funext ⟨i, hi⟩
        by_cases hlt : i < r
        · exact congrFun hc0 ⟨i, hlt⟩
        · have heqi : i = r := by omega
          subst heqi; exact hzr
      exact False.elim (hznz hz0)
  | true =>
      funext j
      have hj := hcomb j
      rw [hzr, Bool.and_true] at hj
      cases hb : rowCombo D c j <;> cases hv : v j <;>
        rw [hb, hv] at hj <;> first | rfl | cases hj

/-- One-step constructive Lagrangian extension of a self-orthogonal code containing 1. -/
theorem extend_self_orth_step {r m : Nat} (hrm : r < m) (D : Mat r (2 * m))
    (hso : IsSelfOrthogonal D) (hrk : matRank D = r)
    (hone : ∃ c1 : Vec r, rowCombo D c1 = vone (2 * m)) :
    ∃ v : Vec (2 * m),
      let D' := appendRow D v
      IsSelfOrthogonal D' ∧
      matRank D' = r + 1 ∧
      (∃ c1' : Vec (r + 1), rowCombo D' c1' = vone (2 * m)) ∧
      (HasMinDualDistGe4 D → HasMinDualDistGe4 D') := by
  let kc := rref_kernel_basis D
  have hrn := rank_nullity_rect D
  have hfree_eq : kc.free = 2 * m - r := by
    change matNullity D = 2 * m - r; omega
  let pred : Fin kc.free → Bool :=
    fun a => Nat.beq (matRank (appendRow D (fun j => kc.basis j a))) (r + 1)
  cases hf : findFin kc.free pred with
  | none =>
      exfalso
      -- Every kernel basis vector lies in rowSpan(D), so kc.basis = D^T * C,
      -- contradicting kc.free = 2*m - r > r = matRank(D^T).
      let C : Mat r kc.free := fun i a => coeffInRowSpan D (fun j => kc.basis j a) i
      have hfac : kc.basis = matMulRect (matTrans D) C := by
        funext j a
        have hno := findFin_none kc.free pred hf a
        have hneq : matRank (appendRow D (fun col => kc.basis col a)) ≠ r + 1 := by
          intro heq
          dsimp [pred] at hno
          rw [heq, Nat.beq_refl] at hno; cases hno
        have hsound := coeffInRowSpan_sound D (fun col => kc.basis col a) hrk hneq
        exact (congrFun hsound j).symm
      -- Show matRank kc.basis = kc.free (since kc.coord * kc.basis = idMat kc.free)
      have hcoord_basis : matMulRect kc.coord kc.basis = idMat kc.free := by
        funext a b
        dsimp [matMulRect, idMat]
        have h1 : ∀ j : Fin (2 * m),
            (kc.coord a j && kc.basis j b) = (beqFin (kc.freeCols a) j && kc.basis j b) := by
          intro j; rw [kc.coord_def, beqFin_comm]
        rw [xorFin_congr (2 * m) h1, xorFin_delta_left, kc.basis_free_diag]
      have hid_rank : matRank (idMat kc.free) = kc.free := by
        have hnull0 : matNullity (idMat kc.free) = 0 := by
          cases hn : matNullity (idMat kc.free) with
          | zero => rfl
          | succ k =>
              rcases exists_nonzero_ker (idMat kc.free) (by omega) with ⟨x, hx, hne⟩
              rw [matVecMul_id] at hx; exact False.elim (hne hx)
        have hrnid := rank_nullity_rect (idMat kc.free)
        omega
      have hle1 : kc.free ≤ matRank kc.basis := by
        have h := matRank_mul_le_right kc.coord kc.basis
        rw [hcoord_basis, hid_rank] at h
        exact h
      have hle2 : matRank kc.basis ≤ matRank (matTrans D) := by
        rw [hfac]
        have ht1 : matRank (matMulRect (matTrans D) C) =
            matRank (matTrans (matMulRect (matTrans D) C)) := (matRank_trans _).symm
        have ht2 : matTrans (matMulRect (matTrans D) C) = matMulRect (matTrans C) D := by
          funext a j
          dsimp [matTrans, matMulRect]
          exact xorFin_congr r (fun i => Bool.and_comm _ _)
        rw [ht1, ht2, matRank_trans]
        exact matRank_mul_le_right (matTrans C) D
      rw [matRank_trans, hrk] at hle2
      omega
  | some a =>
      let v : Vec (2 * m) := fun j => kc.basis j a
      have hv_rk : matRank (appendRow D v) = r + 1 := by
        have hs := findFin_some kc.free pred a hf
        exact Nat.eq_of_beq_eq_true hs
      have hv_ker : matVecMul D v = vzero r := by
        funext i; exact congrFun (congrFun kc.kernel_sound i) a
      have hv_self : vdot v v = false := by
        rcases hone with ⟨c1, hc1⟩
        rw [vdot_self, ← vdot_one_left, ← hc1, vdot_rowCombo_left, hv_ker]
        dsimp [vdot, vzero]
        rw [xorFin_congr r (fun _ => Bool.and_false _), xorFin_false]
      refine ⟨v, ?_, hv_rk, ?_, ?_⟩
      · intro i j
        by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
        · have hri : appendRow D v i = D ⟨i.1, hi⟩ := by
            funext col; dsimp [appendRow]; rw [dite_eq_left hi]
          have hrj : appendRow D v j = D ⟨j.1, hj⟩ := by
            funext col; dsimp [appendRow]; rw [dite_eq_left hj]
          rw [hri, hrj]; exact hso ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · have hri : appendRow D v i = D ⟨i.1, hi⟩ := by
            funext col; dsimp [appendRow]; rw [dite_eq_left hi]
          have hrj : appendRow D v j = v := by
            funext col; dsimp [appendRow]; rw [dite_eq_right hj]
          rw [hri, hrj]; exact congrFun hv_ker ⟨i.1, hi⟩
        · have hri : appendRow D v i = v := by
            funext col; dsimp [appendRow]; rw [dite_eq_right hi]
          have hrj : appendRow D v j = D ⟨j.1, hj⟩ := by
            funext col; dsimp [appendRow]; rw [dite_eq_left hj]
          rw [hri, hrj, vdot_comm]; exact congrFun hv_ker ⟨j.1, hj⟩
        · have hri : appendRow D v i = v := by
            funext col; dsimp [appendRow]; rw [dite_eq_right hi]
          have hrj : appendRow D v j = v := by
            funext col; dsimp [appendRow]; rw [dite_eq_right hj]
          rw [hri, hrj]; exact hv_self
      · rcases hone with ⟨c1, hc1⟩
        refine ⟨fun i => if h : i.1 < r then c1 ⟨i.1, h⟩ else false, ?_⟩
        funext j
        rw [← congrFun hc1 j]
        dsimp [rowCombo, matVecMul, matTrans, appendRow, xorFin]
        have hnot : ¬ (r < r) := by omega
        rw [dite_eq_right hnot, dite_eq_right hnot, Bool.and_false, Bool.xor_false]
        apply xorFin_congr r
        intro i; simp only [i.2, ite_true]
      · intro hd4 x hx hnz
        exact hd4 x (ker_appendRow_sub D v x hx) hnz

/-- Multi-step constructive Lagrangian extension: extends any r x (2m) full-rank
    self-orthogonal matrix D containing 1 (r + k = m) into a [2m, m] SelfDualCode
    whose first r rows coincide with D. -/
theorem extend_self_orth_multi : (k : Nat) → {r m : Nat} → (hrm : r + k = m) →
    (D : Mat r (2 * m)) → IsSelfOrthogonal D → matRank D = r →
    (∃ c1 : Vec r, rowCombo D c1 = vone (2 * m)) →
    ∃ C : SelfDualCode m,
      (∀ i : Fin r, C.G ⟨i.1, by omega⟩ = D i) ∧
      (HasMinDualDistGe4 D → C.HasMinDistGe4)
  | 0, r, m, hrm, D, hso, hrk, _ => by
      have heq : r = m := by omega
      subst heq
      exact ⟨⟨D, hso, hrk⟩, fun _ => rfl, fun hd4 => hd4⟩
  | k + 1, r, m, hrm, D, hso, hrk, hone => by
      have hlt : r < m := by omega
      rcases extend_self_orth_step hlt D hso hrk hone with ⟨v, hso', hrk', hone', hd4'⟩
      rcases extend_self_orth_multi k (r := r + 1) (m := m) (by omega)
        (appendRow D v) hso' hrk' hone' with ⟨C, hrows, hd4C⟩
      refine ⟨C, ?_, fun hd4 => hd4C (hd4' hd4)⟩
      intro i
      have hi := hrows ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      funext j
      have hj := congrFun hi j
      dsimp [appendRow] at hj
      simp only [i.2, ite_true] at hj
      exact hj

/-! ### 6. Theorem 2: Grand Self-Dual Code Embedding Theorem (All n >= 1, All k >= 0) -/

/-- Reverse direction (all m >= 1, all n, any puncture coordinate p):
    any n codewords of a [2m, m] self-dual code vanishing at coordinate p
    yield a pure-cubic parity list of length 2m - 1 representing the restricted
    canonical code form. -/
theorem self_dual_subspace_to_parity_set {k n : Nat} (C : SelfDualCode (k + 1))
    (p : Fin (2 * (k + 1))) (W : Fin n → Vec (k + 1))
    (hp : ∀ i : Fin n, rowCombo C.G (W i) p = false) :
    let Y : Mat (2 * k + 1) n :=
      fun j i => rowCombo C.G (W i)
        ⟨(skipFin (⟨p.1, by omega⟩ : Fin ((2 * k + 1) + 1)) j).1, by omega⟩
    (matToList Y).length = 2 * k + 1 ∧
    IsPureCubicList (matToList Y) ∧
    (∀ a b c : Fin n, moment3 (matToList Y) a b c = codeForm C.G (W a) (W b) (W c)) := by
  intro Y
  have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  refine ⟨matToList_length Y, ⟨?_, ?_⟩, ?_⟩
  · intro a
    rw [moment1_matToList]
    have hv := self_orth_rowCombo C.self_orth (W a) (W a)
    rw [vdot_self, xorFin_cast hlen, xorFin_skip (2 * k + 1) ⟨p.1, by omega⟩] at hv
    have hp_a : rowCombo C.G (W a) ⟨p.1, by omega⟩ = false := hp a
    rw [hp_a, Bool.false_xor] at hv
    exact hv
  · intro a b
    rw [moment2_matToList]
    have hv := self_orth_rowCombo C.self_orth (W a) (W b)
    dsimp [vdot] at hv
    rw [xorFin_cast hlen, xorFin_skip (2 * k + 1) ⟨p.1, by omega⟩] at hv
    have hp_a : rowCombo C.G (W a) ⟨p.1, by omega⟩ = false := hp a
    rw [hp_a, Bool.false_and, Bool.false_xor] at hv
    exact hv
  · intro a b c
    rw [moment3_matToList]
    dsimp [codeForm, vtriple]
    rw [xorFin_cast hlen, xorFin_skip (2 * k + 1) ⟨p.1, by omega⟩]
    have hp_a : rowCombo C.G (W a) ⟨p.1, by omega⟩ = false := hp a
    rw [hp_a, Bool.false_and, Bool.false_and, Bool.false_xor]

/-- Helper: weight-2 vector decomposes cleanly into its two distinct active indices. -/
theorem vweight_two_indices : {m : Nat} → (x : Vec m) → vweight x = 2 →
    ∃ p1 p2 : Fin m, p1 ≠ p2 ∧ x p1 = true ∧ x p2 = true ∧
      ∀ q : Fin m, x q = true → q = p1 ∨ q = p2
  | 0,     _, hw => by cases hw
  | m + 1, x, hw => by
      dsimp [vweight, countFin] at hw
      let xlo : Vec m := fun i => x ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      cases htop : x ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
          rw [htop] at hw; dsimp [cond] at hw
          have hwlo : vweight xlo = 2 := by dsimp [vweight]; omega
          rcases vweight_two_indices xlo hwlo with ⟨p1, p2, hne, hp1, hp2, hall⟩
          refine ⟨⟨p1.1, Nat.lt_succ_of_lt p1.2⟩, ⟨p2.1, Nat.lt_succ_of_lt p2.2⟩, ?_, hp1, hp2, ?_⟩
          · intro h; have hv := congrArg Fin.val h; dsimp only at hv; exact hne (Fin.ext hv)
          · intro q hq
            by_cases hlt : q.1 < m
            · rcases hall ⟨q.1, hlt⟩ hq with h1 | h2
              · left; have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
              · right; have hv := congrArg Fin.val h2; dsimp only at hv; exact Fin.ext hv
            · have hqlt : q.1 < m + 1 := q.2
              have hqm : q.1 = m := by omega
              have hqeq : q = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hqm
              rw [hqeq, htop] at hq; cases hq
      | true =>
          rw [htop] at hw; dsimp [cond] at hw
          have hwlo : countFin m xlo = 1 := by
            change countFin m xlo + 1 = 2 at hw; omega
          cases hf : findFin m xlo with
          | none =>
              have hall0 : ∀ i : Fin m, xlo i = false := findFin_none m xlo hf
              rw [countFin_congr m hall0, countFin_false] at hwlo; cases hwlo
          | some p1 =>
              have hp1 : xlo p1 = true := findFin_some m xlo p1 hf
              have huniq : ∀ i : Fin m, xlo i = true → i = p1 := by
                intro i hi
                cases hb : beqFin i p1 with
                | true => exact (beqFin_true_iff i p1).mp hb
                | false =>
                    have hne : i ≠ p1 := (beqFin_false_iff i p1).mp hb
                    have hle : 2 ≤ countFin m xlo := by
                      let g : Fin m → Bool := fun k => beqFin k i || beqFin k p1
                      have hsub : ∀ k : Fin m, g k = true → xlo k = true := by
                        intro k hk
                        dsimp [g] at hk
                        cases hki : beqFin k i with
                        | true => rw [(beqFin_true_iff k i).mp hki]; exact hi
                        | false =>
                            rw [hki, Bool.false_or] at hk
                            rw [(beqFin_true_iff k p1).mp hk]; exact hp1
                      have h2 : countFin m g = 2 := by
                        have hsum : ∀ (s : Nat) (u v : Fin s → Bool),
                            (∀ t, u t = true → v t = false) →
                            countFin s (fun t => u t || v t) = countFin s u + countFin s v := by
                          intro s
                          induction s with
                          | zero => intro _ _ _; rfl
                          | succ s ih =>
                              intro u v hd
                              dsimp [countFin]
                              rw [ih (fun t => u ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
                                     (fun t => v ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
                                     (fun t ht => hd ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ht)]
                              cases hu : u ⟨s, Nat.lt_succ_self s⟩
                              · cases v ⟨s, Nat.lt_succ_self s⟩ <;>
                                  simp only [Bool.false_or, cond] <;> omega
                              · rw [hd ⟨s, Nat.lt_succ_self s⟩ hu]
                                simp only [Bool.true_or, cond]; omega
                        rw [hsum m (fun k => beqFin k i) (fun k => beqFin k p1) (fun k hk => by
                          rw [(beqFin_true_iff k i).mp hk]
                          exact (beqFin_false_iff i p1).mpr hne)]
                        rw [countFin_delta m i, countFin_delta m p1]
                      have hle' := countFin_le m g xlo hsub
                      omega
                    omega
              refine ⟨⟨p1.1, Nat.lt_succ_of_lt p1.2⟩, ⟨m, Nat.lt_succ_self m⟩, ?_, hp1, htop, ?_⟩
              · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
              · intro q hq
                by_cases hlt : q.1 < m
                · left
                  have hv := congrArg Fin.val (huniq ⟨q.1, hlt⟩ hq)
                  dsimp only at hv; exact Fin.ext hv
                · right
                  have hqlt : q.1 < m + 1 := q.2
                  have hv : q.1 = m := by omega
                  exact Fin.ext hv

/-- Helper: xorFin over a vector supported on two distinct indices p1 != p2. -/
theorem xorFin_support_two {m : Nat} (f x : Vec m) (p1 p2 : Fin m)
    (hne : p1 ≠ p2) (hp1 : x p1 = true) (hp2 : x p2 = true)
    (hall : ∀ q : Fin m, x q = true → q = p1 ∨ q = p2) :
    xorFin m (fun q => f q && x q) = xor (f p1) (f p2) := by
  have heq : ∀ q : Fin m, (f q && x q) =
      xor (f q && beqFin q p1) (f q && beqFin q p2) := by
    intro q
    cases hxq : x q with
    | true =>
        rcases hall q hxq with h1 | h2
        · rw [h1, beqFin_self, (beqFin_false_iff p1 p2).mpr hne,
              Bool.and_true, Bool.and_false, Bool.xor_false]
        · rw [h2, beqFin_self, (beqFin_false_iff p2 p1).mpr hne.symm,
              Bool.and_true, Bool.and_false, Bool.false_xor]
    | false =>
        have hne1 : q ≠ p1 := fun h => by rw [h, hp1] at hxq; cases hxq
        have hne2 : q ≠ p2 := fun h => by rw [h, hp2] at hxq; cases hxq
        rw [(beqFin_false_iff q p1).mpr hne1, (beqFin_false_iff q p2).mpr hne2,
            Bool.and_false]; rfl
  rw [xorFin_congr m heq, xorFin_xor, xorFin_delta_right p1 f, xorFin_delta_right p2 f]

/-- Forward direction (Theorem 2, all n >= 1, all k >= 0):
    Every odd-length pure-cubic parity list S of length 2n + 1 + 2k representing a
    non-degenerate form T embeds into a [2(n+1+k), n+1+k] self-dual code C such that
    T equals the restriction of T_C to an n-dimensional subspace W <= C / <1> vanishing
    at the puncture coordinate. Moreover, whenever S is reduced (which holds automatically
    for any minimal-length list), C satisfies d(C) >= 4. -/
theorem parity_set_to_self_dual_embedding {n k : Nat} (S : List (Vec n)) (T : Alt3Form n)
    (hlen : S.length = 2 * n + 1 + 2 * k)
    (hrep : RepresentsPureCubic S T) (hnd : IsNonDegenerate T) :
    let m := n + 1 + k
    ∃ (C : SelfDualCode m) (W : Fin n → Vec m),
      (∀ i : Fin n, rowCombo C.G (W i) ⟨2 * m - 1, by omega⟩ = false) ∧
      (∀ c : Vec n, (fun j => xorFin n (fun i => c i && W i j)) = vzero m → c = vzero n) ∧
      (∀ a b c : Fin n, codeForm C.G (W a) (W b) (W c) = T.eval a b c) ∧
      (IsReducedParityList S → C.HasMinDistGe4) := by
  intro m
  let Y : Mat S.length n := listToMat S
  -- Build the (n + 1) x (2 * m) extended self-orthogonal generator matrix D:
  -- Row 0 is the all-ones vector 1_{2m}; Row (i + 1) is (Y^T_i | 0).
  let D : Mat (n + 1) (2 * m) := fun r j =>
    match r with
    | ⟨0, _⟩       => true
    | ⟨i + 1, hi⟩  => if hj : j.1 < S.length then Y ⟨j.1, hj⟩ ⟨i, by omega⟩ else false
  have h2m_eq : 2 * m = S.length + 1 := by omega
  have hD_row0 : D ⟨0, Nat.zero_lt_succ n⟩ = vone (2 * m) := by
    funext j; rfl
  have hD_vone : ∃ c1 : Vec (n + 1), rowCombo D c1 = vone (2 * m) :=
    ⟨unitVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩, by rw [rowCombo_unit]; exact hD_row0⟩
  have hD_row_succ : ∀ (i : Fin n) (j : Fin (2 * m)),
      D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j =
      if hj : j.1 < S.length then Y ⟨j.1, hj⟩ i else false := by
    intro i j; rfl
  have hD_self_orth : IsSelfOrthogonal D := by
    have hvone_even : xorFin (2 * m) (fun _ => true) = false := by
      rw [xorFin_eq_countFin_mod2, countFin_true]
      have hm0 : (2 * m) % 2 = 0 := by omega
      rw [hm0]; rfl
    have hsplit_last : ∀ (f : Fin (2 * m) → Bool),
        xorFin (2 * m) f =
        xor (xorFin S.length (fun j => f ⟨j.1, by omega⟩)) (f ⟨S.length, by omega⟩) := by
      intro f
      rw [xorFin_cast h2m_eq f]; rfl
    intro r1 r2
    cases hr1 : r1.1 with
    | zero =>
        cases hr2 : r2.1 with
        | zero =>
            have e1 : r1 = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr1
            have e2 : r2 = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr2
            rw [e1, e2, hD_row0, vdot_self]; exact hvone_even
        | succ i2 =>
            have hi2 : i2 < n := by omega
            have e1 : r1 = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr1
            have e2 : r2 = ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ := Fin.ext hr2
            rw [e1, e2, hD_row0, vdot_one_left, hsplit_last]
            have hnot : ¬ (S.length < S.length) := by omega
            have hlast : D ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ ⟨S.length, by omega⟩ = false := by
              rw [hD_row_succ ⟨i2, hi2⟩]; exact dite_eq_right hnot
            rw [hlast, Bool.xor_false]
            have hlow : ∀ j : Fin S.length,
                D ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ ⟨j.1, by omega⟩ = Y j ⟨i2, hi2⟩ := by
              intro j; rw [hD_row_succ ⟨i2, hi2⟩, dite_eq_left j.2]
            rw [xorFin_congr S.length hlow, ← moment1_eq_xorFin_listToMat]
            exact hrep.1.1 ⟨i2, hi2⟩
    | succ i1 =>
        have hi1 : i1 < n := by omega
        cases hr2 : r2.1 with
        | zero =>
            have e1 : r1 = ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ := Fin.ext hr1
            have e2 : r2 = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr2
            rw [e1, e2, hD_row0, vdot_comm, vdot_one_left, hsplit_last]
            have hnot : ¬ (S.length < S.length) := by omega
            have hlast : D ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ ⟨S.length, by omega⟩ = false := by
              rw [hD_row_succ ⟨i1, hi1⟩]; exact dite_eq_right hnot
            rw [hlast, Bool.xor_false]
            have hlow : ∀ j : Fin S.length,
                D ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ ⟨j.1, by omega⟩ = Y j ⟨i1, hi1⟩ := by
              intro j; rw [hD_row_succ ⟨i1, hi1⟩, dite_eq_left j.2]
            rw [xorFin_congr S.length hlow, ← moment1_eq_xorFin_listToMat]
            exact hrep.1.1 ⟨i1, hi1⟩
        | succ i2 =>
            have hi2 : i2 < n := by omega
            have e1 : r1 = ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ := Fin.ext hr1
            have e2 : r2 = ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ := Fin.ext hr2
            rw [e1, e2]; dsimp [vdot]; rw [hsplit_last]
            have hnot : ¬ (S.length < S.length) := by omega
            have hlast : (D ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ ⟨S.length, by omega⟩ &&
                          D ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ ⟨S.length, by omega⟩) = false := by
              rw [hD_row_succ ⟨i1, hi1⟩, dite_eq_right hnot, Bool.false_and]
            rw [hlast, Bool.xor_false]
            have hlow : ∀ j : Fin S.length,
                (D ⟨i1 + 1, Nat.succ_lt_succ hi1⟩ ⟨j.1, by omega⟩ &&
                 D ⟨i2 + 1, Nat.succ_lt_succ hi2⟩ ⟨j.1, by omega⟩) =
                (Y j ⟨i1, hi1⟩ && Y j ⟨i2, hi2⟩) := by
              intro j
              rw [hD_row_succ ⟨i1, hi1⟩, hD_row_succ ⟨i2, hi2⟩,
                  dite_eq_left j.2, dite_eq_left j.2]
            rw [xorFin_congr S.length hlow, ← moment2_eq_xorFin_listToMat]
            exact hrep.1.2 ⟨i1, hi1⟩ ⟨i2, hi2⟩
  have hY_rank : matRank Y = n := nondegenerate_full_col_rank hrep hnd
  have hY_null0 : matNullity Y = 0 := by
    have hrn := (rank_nullity_rect Y).1; omega
  have hD_rank : matRank D = n + 1 := by
    have hkerDT : ∀ c : Vec (n + 1), rowCombo D c = vzero (2 * m) → c = vzero (n + 1) := by
      intro c hc
      have hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = false := by
        have hlast := congrFun hc ⟨S.length, by omega⟩
        dsimp [rowCombo, matVecMul, matTrans, vzero] at hlast
        rw [xorFin_cons] at hlast
        have htail : ∀ i : Fin n,
            (D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨S.length, by omega⟩ &&
             c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = false := by
          intro i; rw [hD_row_succ i]
          have hnot : ¬ (S.length < S.length) := by omega
          rw [dite_eq_right hnot, Bool.false_and]
        rw [xorFin_congr n htail, xorFin_false, Bool.xor_false] at hlast
        have hr0 : D ⟨0, Nat.zero_lt_succ n⟩ ⟨S.length, by omega⟩ = true := rfl
        rw [hr0, Bool.true_and] at hlast
        exact hlast
      let ctail : Vec n := fun i => c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hYctail : matVecMul Y ctail = vzero S.length := by
        funext j
        have hj := congrFun hc ⟨j.1, by omega⟩
        dsimp [rowCombo, matVecMul, matTrans, vzero] at hj ⊢
        rw [xorFin_cons] at hj
        rw [hc0, Bool.and_false, Bool.false_xor] at hj
        have heq : ∀ i : Fin n,
            (D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1, by omega⟩ &&
             c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = (Y j i && ctail i) := by
          intro i; rw [hD_row_succ i, dite_eq_left j.2]
        rw [xorFin_congr n heq] at hj
        exact hj
      have hctail0 : ctail = vzero n := kernel_trivial_of_nullity_zero Y hY_null0 ctail hYctail
      funext ⟨r, hr⟩
      cases r with
      | zero => exact hc0
      | succ i => exact congrFun hctail0 ⟨i, by omega⟩
    have hnullDT : matNullity (matTrans D) = 0 := by
      cases hn : matNullity (matTrans D) with
      | zero => rfl
      | succ _ =>
          rcases exists_nonzero_ker (matTrans D) (by omega) with ⟨c, hc, hne⟩
          exact False.elim (hne (hkerDT c hc))
    have hrnDT := (rank_nullity_rect (matTrans D)).1
    rw [← matRank_trans]; omega
  have hD_dist4 : IsReducedParityList S → HasMinDualDistGe4 D := by
    intro hred x hx hnz
    have heven : vweight x % 2 = 0 := by
      have h0 : xorFin (2 * m) (fun j => D ⟨0, Nat.zero_lt_succ n⟩ j && x j) = false :=
        congrFun hx ⟨0, Nat.zero_lt_succ n⟩
      have h1 : ∀ j : Fin (2 * m), (D ⟨0, Nat.zero_lt_succ n⟩ j && x j) = x j := by
        intro j; rw [hD_row0]; exact Bool.true_and (x j)
      rw [xorFin_congr (2 * m) h1, xorFin_eq_countFin_mod2] at h0
      cases hm2 : countFin (2 * m) x % 2 with
      | zero => exact hm2
      | succ r =>
          have hr : r = 0 := by omega
          subst hr; rw [hm2] at h0; cases h0
    have hpos : 0 < vweight x := by
      cases hw : vweight x with
      | zero =>
          exfalso; apply hnz; funext j
          cases hxj : x j with
          | false => rfl
          | true =>
              have hle := countFin_le (2 * m) (fun q => beqFin q j) x (fun q hq => by
                rw [(beqFin_true_iff q j).mp hq]; exact hxj)
              rw [countFin_delta] at hle
              change countFin (2 * m) x = 0 at hw; omega
      | succ _ => omega
    by_cases h2 : vweight x = 2
    · exfalso
      rcases vweight_two_indices x h2 with ⟨p1, p2, hne, hp1, hp2, hall⟩
      have hcol_eq : ∀ i : Fin n,
          D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p1 = D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p2 := by
        intro i
        have hi := congrFun hx ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        dsimp [matVecMul, vzero] at hi
        rw [xorFin_support_two _ x p1 p2 hne hp1 hp2 hall] at hi
        cases h1 : D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p1 <;>
          cases h2' : D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p2 <;>
          rw [h1, h2'] at hi <;> first | rfl | cases hi
      by_cases hlt1 : p1.1 < S.length
      · by_cases hlt2 : p2.1 < S.length
        · have hne' : (⟨p1.1, hlt1⟩ : Fin S.length) ≠ ⟨p2.1, hlt2⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; exact hne (Fin.ext hv)
          apply hred.2 ⟨p1.1, hlt1⟩ ⟨p2.1, hlt2⟩ hne'
          funext i
          have hi := hcol_eq i
          rw [hD_row_succ i, hD_row_succ i, dite_eq_left hlt1, dite_eq_left hlt2] at hi
          exact hi
        · apply hred.1 ⟨p1.1, hlt1⟩
          funext i
          have hi := hcol_eq i
          rw [hD_row_succ i, hD_row_succ i, dite_eq_left hlt1, dite_eq_right hlt2] at hi
          exact hi
      · have hlt2 : p2.1 < S.length := by
          have hv : p1.1 ≠ p2.1 := fun h => hne (Fin.ext h)
          omega
        apply hred.1 ⟨p2.1, hlt2⟩
        funext i
        have hi := hcol_eq i
        rw [hD_row_succ i, hD_row_succ i, dite_eq_right hlt1, dite_eq_left hlt2] at hi
        exact hi.symm
    · omega
  rcases extend_self_orth_multi k (r := n + 1) (m := m) (by omega)
      D hD_self_orth hD_rank hD_vone with ⟨C, hrows, hd4C⟩
  let W : Fin n → Vec m := fun i => unitVec m ⟨i.1 + 1, by omega⟩
  have hrcW : ∀ i : Fin n, rowCombo C.G (W i) = D ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    intro i; dsimp [W]; rw [rowCombo_unit]
    exact hrows ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  refine ⟨C, W, ?_, ?_, ?_, fun hred => hd4C (hD_dist4 hred)⟩
  · intro i
    rw [hrcW i, hD_row_succ i]
    have hnot : ¬ (2 * m - 1 < S.length) := by omega
    exact dite_eq_right hnot
  · intro c hc
    funext i
    have hi := congrFun hc ⟨i.1 + 1, by omega⟩
    dsimp [W, unitVec, vzero] at hi
    have h1 : ∀ a : Fin n, (c a && beqFin (⟨i.1 + 1, by omega⟩ : Fin m) ⟨a.1 + 1, by omega⟩) =
        (c a && beqFin a i) := by
      intro a
      cases hb : beqFin a i with
      | true =>
          have e := (beqFin_true_iff a i).mp hb; subst e
          rw [beqFin_self]
      | false =>
          have hne : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨a.1 + 1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv
            exact (beqFin_false_iff a i).mp hb (Fin.ext (by omega))
          rw [(beqFin_false_iff _ _).mpr hne]
    rw [xorFin_congr n h1, xorFin_delta_right i c] at hi
    exact hi
  · intro a b c
    dsimp [codeForm, vtriple]
    rw [hrcW a, hrcW b, hrcW c, ← hrep.2 a b c, moment3_eq_xorFin_listToMat]
    rw [xorFin_cast h2m_eq]
    dsimp [xorFin]
    have hnot : ¬ (S.length < S.length) := by omega
    rw [hD_row_succ a ⟨S.length, by omega⟩, dite_eq_right hnot,
        Bool.false_and, Bool.false_and, Bool.xor_false]
    apply xorFin_congr S.length
    intro j
    rw [hD_row_succ a, hD_row_succ b, hD_row_succ c,
        dite_eq_left j.2, dite_eq_left j.2, dite_eq_left j.2]

theorem matToList_get : {t n : Nat} → (Y : Mat t n) → (idx : Nat) → (hidx : idx < t) →
    (matToList Y)[idx]'(by rw [matToList_length]; exact hidx) = Y ⟨t - 1 - idx, by omega⟩
  | 0,     _, _, _, hidx => by cases hidx
  | t + 1, _, Y, 0, _ => by
      change Y ⟨t, Nat.lt_succ_self t⟩ = Y ⟨t + 1 - 1 - 0, by omega⟩
      rfl
  | t + 1, _, Y, idx + 1, hidx => by
      have hlt : idx < t := by omega
      change (matToList (fun (j : Fin t) => Y ⟨j.1, Nat.lt_succ_of_lt j.2⟩))[idx]'(by rw [matToList_length]; exact hlt) =
             Y ⟨t + 1 - 1 - (idx + 1), by omega⟩
      rw [matToList_get (fun (j : Fin t) => Y ⟨j.1, Nat.lt_succ_of_lt j.2⟩) idx hlt]
      have hv : t - 1 - idx = t + 1 - 1 - (idx + 1) := by omega
      have heq : (⟨t - 1 - idx, by omega⟩ : Fin (t + 1)) = ⟨t + 1 - 1 - (idx + 1), by omega⟩ := Fin.ext hv
      rw [heq]

/-- Helper: weight-2 vector of two distinct unit vectors. -/
theorem vweight_vxor_two_units {m : Nat} (q1 q2 : Fin m) (hne : q1 ≠ q2) :
    vweight (vxor (unitVec m q1) (unitVec m q2)) = 2 := by
  have hsum := vweight_vand_add_vxor (unitVec m q1) (unitVec m q2)
  have hw1 : vweight (unitVec m q1) = 1 := countFin_delta m q1
  have hw2 : vweight (unitVec m q2) = 1 := countFin_delta m q2
  have hwand : vweight (vand (unitVec m q1) (unitVec m q2)) = 0 := by
    change countFin m (fun i => beqFin i q1 && beqFin i q2) = 0
    have hz : ∀ i : Fin m, (beqFin i q1 && beqFin i q2) = false := by
      intro i
      cases h1 : beqFin i q1 with
      | false => rfl
      | true =>
          have e := (beqFin_true_iff i q1).mp h1
          subst e; rw [(beqFin_false_iff i q2).mpr hne]; rfl
    rw [countFin_congr m hz, countFin_false]
  omega

/-- Helper: inner product with e_{q1} ^ e_{q2}. -/
theorem vdot_vxor_two_units {m : Nat} (u : Vec m) (q1 q2 : Fin m) :
    vdot u (vxor (unitVec m q1) (unitVec m q2)) = xor (u q1) (u q2) := by
  rw [vdot_vxor_right]
  dsimp [vdot, unitVec]
  rw [xorFin_delta_right q1 u, xorFin_delta_right q2 u]

/-- Helper: inverse of skipFin at any q != p. -/
theorem exists_skipFin_eq {k : Nat} (p q : Fin (k + 1)) (hne : q ≠ p) :
    ∃ j : Fin k, skipFin p j = q := by
  have hvne : q.1 ≠ p.1 := fun h => hne (Fin.ext h)
  by_cases hlt : q.1 < p.1
  · refine ⟨⟨q.1, by omega⟩, ?_⟩
    dsimp [skipFin]; simp only [hlt, ite_true]
  · refine ⟨⟨q.1 - 1, by omega⟩, ?_⟩
    dsimp [skipFin]
    have hnot : ¬ (q.1 - 1 < p.1) := by omega
    simp only [hnot, ite_false]
    have hv : q.1 - 1 + 1 = q.1 := by omega
    exact Fin.ext hv

/-- Exact k = 0 OP5 biconditional (Theorem 2, k = 0): a non-degenerate pure-cubic form T
    on n qubits admits a tight (2n + 1)-element reduced parity set IF AND ONLY IF it embeds
    as the canonical quotient form of a [2n + 2, n + 1, >= 4] self-dual code at the puncture
    coordinate 2n + 1. -/
theorem op5_tight_iff_self_dual_d4 {n : Nat} (T : Alt3Form n) (hnd : IsNonDegenerate T) :
    (∃ S : List (Vec n), S.length = 2 * n + 1 ∧ IsReducedParityList S ∧ RepresentsPureCubic S T) ↔
    (∃ (C : SelfDualCode (n + 1)) (W : Fin n → Vec (n + 1)),
      C.HasMinDistGe4 ∧
      (∀ i : Fin n, rowCombo C.G (W i) ⟨2 * (n + 1) - 1, by omega⟩ = false) ∧
      (∀ a b c : Fin n, codeForm C.G (W a) (W b) (W c) = T.eval a b c)) := by
  constructor
  · rintro ⟨S, hlen, hred, hrep⟩
    rcases parity_set_to_self_dual_embedding (k := 0) S T (by omega) hrep hnd with
      ⟨C, W, hp, _, hform, hd4⟩
    exact ⟨C, W, hd4 hred, hp, hform⟩
  · rintro ⟨C, W, hd4, hp, hform⟩
    let p : Fin (2 * (n + 1)) := ⟨2 * (n + 1) - 1, by omega⟩
    let p' : Fin ((2 * n + 1) + 1) := ⟨p.1, by omega⟩
    let Y : Mat (2 * n + 1) n :=
      fun j i => rowCombo C.G (W i) ⟨(skipFin p' j).1, by omega⟩
    let S : List (Vec n) := matToList Y
    have hsd := self_dual_subspace_to_parity_set C p W hp
    have hlen : S.length = 2 * n + 1 := hsd.1
    have hrep : RepresentsPureCubic S T :=
      ⟨hsd.2.1, fun a b c => by rw [hsd.2.2 a b c, hform a b c]⟩
    -- Build G' : Mat (n + 1) (2 * (n + 1)) with row 0 = vone and row (i+1) = rowCombo C.G (W i).
    rcases self_dual_contains_vone C with ⟨c1, hc1⟩
    let A : Mat (n + 1) (n + 1) := fun r =>
      match r with
      | ⟨0, _⟩      => c1
      | ⟨i + 1, hi⟩ => W ⟨i, by omega⟩
    let G' : Mat (n + 1) (2 * (n + 1)) := matMulRect A C.G
    have hG'_row0 : G' ⟨0, Nat.zero_lt_succ n⟩ = vone (2 * (n + 1)) := by
      funext j
      have h1 : G' ⟨0, Nat.zero_lt_succ n⟩ j = rowCombo C.G c1 j := by
        dsimp [G', A, matMulRect, rowCombo, matVecMul, matTrans]
        exact xorFin_congr (n + 1) (fun r => Bool.and_comm _ _)
      rw [h1, hc1]
    have hG'_row_succ : ∀ i : Fin n, G' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = rowCombo C.G (W i) := by
      intro i; funext j
      dsimp [G', A, matMulRect, rowCombo, matVecMul, matTrans]
      exact xorFin_congr (n + 1) (fun r => Bool.and_comm _ _)
    -- Show G' has trivial left kernel (matRank G' = n + 1), hence ker(G') <= ker(C.G).
    have hY_rk : matRank (listToMat S) = n := nondegenerate_full_col_rank hrep hnd
    have hY_null0 : matNullity (listToMat S) = 0 := by
      have hrn := (rank_nullity_rect (listToMat S)).1; omega
    have hG'_left_ker0 : ∀ c : Vec (n + 1), rowCombo G' c = vzero (2 * (n + 1)) → c = vzero (n + 1) := by
      intro c hc
      have hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = false := by
        have hp_ev := congrFun hc p
        dsimp [rowCombo, matVecMul, matTrans, vzero] at hp_ev
        rw [xorFin_cons] at hp_ev
        have htail : ∀ i : Fin n,
            (G' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p && c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = false := by
          intro i; rw [hG'_row_succ i, hp i, Bool.false_and]
        rw [xorFin_congr n htail, xorFin_false, Bool.xor_false, hG'_row0] at hp_ev
        dsimp [vone] at hp_ev; rw [Bool.true_and] at hp_ev; exact hp_ev
      let ctail : Vec n := fun i => c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hSctail : matVecMul (listToMat S) ctail = vzero S.length := by
        funext j
        have hjlt : j.1 < 2 * n + 1 := by omega
        let k : Fin (2 * n + 1) := ⟨2 * n + 1 - 1 - j.1, by omega⟩
        let q : Fin (2 * (n + 1)) := ⟨(skipFin p' k).1, by omega⟩
        have hq := congrFun hc q
        dsimp [rowCombo, matVecMul, matTrans, vzero] at hq
        rw [xorFin_cons, hc0, Bool.and_false, Bool.false_xor] at hq
        dsimp [matVecMul, listToMat, vzero]
        have hget : S[j.1] = Y k := matToList_get Y j.1 hjlt
        rw [hget]
        have heq : ∀ i : Fin n, (Y k i && ctail i) =
            (G' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ q && c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
          intro i; rw [hG'_row_succ i]
        rw [xorFin_congr n heq]; exact hq
      have hctail0 : ctail = vzero n := kernel_trivial_of_nullity_zero (listToMat S) hY_null0 ctail hSctail
      funext ⟨r, hr⟩
      cases r with
      | zero => exact hc0
      | succ i => exact congrFun hctail0 ⟨i, by omega⟩
    have hA_trans_ker0 : ∀ c : Vec (n + 1), matVecMul (matTrans A) c = vzero (n + 1) → c = vzero (n + 1) := by
      intro c hc
      apply hG'_left_ker0 c
      have hG'_t : matTrans G' = matMulRect (matTrans C.G) (matTrans A) := by
        funext j r; dsimp [matTrans, G', matMulRect]
        exact xorFin_congr (n + 1) (fun s => Bool.and_comm _ _)
      dsimp [rowCombo]
      rw [hG'_t, matMulRect_vec, hc, matVecMul_zero]
    have hker_G'_to_CG : ∀ x : Vec (2 * (n + 1)),
        matVecMul G' x = vzero (n + 1) → matVecMul C.G x = vzero (n + 1) := by
      intro x hx
      funext r
      rcases solve_rect_full_rank (matTrans A) rfl hA_trans_ker0 (unitVec (n + 1) r) with ⟨c, hc⟩
      have hdot : vdot c (matVecMul G' x) = vdot (unitVec (n + 1) r) (matVecMul C.G x) := by
        rw [← hc]
        dsimp [G']
        rw [matMulRect_vec, ← vdot_rowCombo_left]
        rfl
      rw [hx] at hdot
      dsimp [vdot, vzero, unitVec] at hdot
      have hcomm : ∀ i : Fin (n + 1), (beqFin i r && matVecMul C.G x i) = (beqFin r i && matVecMul C.G x i) :=
        fun i => by rw [beqFin_comm]
      rw [xorFin_congr (n + 1) (fun _ => Bool.and_false _), xorFin_false,
          xorFin_congr (n + 1) hcomm, xorFin_delta_left] at hdot
      exact hdot.symm
    -- Prove IsReducedParityList S by ruling out weight-2 codewords in ker(C.G) via hd4.
    have hred : IsReducedParityList S := by
      constructor
      · intro j hj0
        have hjlt : j.1 < 2 * n + 1 := by omega
        let k : Fin (2 * n + 1) := ⟨2 * n + 1 - 1 - j.1, by omega⟩
        let q : Fin (2 * (n + 1)) := ⟨(skipFin p' k).1, by omega⟩
        have hqp : q ≠ p := by
          intro h
          have hv : (skipFin p' k).1 = p'.1 := congrArg Fin.val h
          exact skipFin_ne p' k (Fin.ext hv)
        let x : Vec (2 * (n + 1)) := vxor (unitVec (2 * (n + 1)) q) (unitVec (2 * (n + 1)) p)
        have hx_G' : matVecMul G' x = vzero (n + 1) := by
          funext ⟨r, hr⟩
          cases r with
          | zero =>
              change vdot (G' ⟨0, Nat.zero_lt_succ n⟩) x = false
              rw [hG'_row0, vdot_vxor_two_units]; rfl
          | succ i =>
              have hi : i < n := by omega
              change vdot (G' ⟨i + 1, Nat.succ_lt_succ hi⟩) x = false
              rw [hG'_row_succ ⟨i, hi⟩, vdot_vxor_two_units, hp ⟨i, hi⟩, Bool.xor_false]
              have hget : S[j.1] = Y k := matToList_get Y j.1 hjlt
              have h0 := congrFun (hget.symm.trans hj0) ⟨i, hi⟩
              exact h0
        have hx_nz : x ≠ vzero (2 * (n + 1)) := by
          intro h0
          have h := congrFun h0 q
          dsimp [x, vxor, unitVec, vzero] at h
          rw [beqFin_self, (beqFin_false_iff q p).mpr hqp] at h; cases h
        have hge4 := hd4 x (hker_G'_to_CG x hx_G') hx_nz
        have hw2 : vweight x = 2 := vweight_vxor_two_units q p hqp
        omega
      · intro j1 j2 hne heq
        have hj1 : j1.1 < 2 * n + 1 := by omega
        have hj2 : j2.1 < 2 * n + 1 := by omega
        let k1 : Fin (2 * n + 1) := ⟨2 * n + 1 - 1 - j1.1, by omega⟩
        let k2 : Fin (2 * n + 1) := ⟨2 * n + 1 - 1 - j2.1, by omega⟩
        have hk_ne : k1 ≠ k2 := by
          intro hk
          have hv : 2 * n + 1 - 1 - j1.1 = 2 * n + 1 - 1 - j2.1 := congrArg Fin.val hk
          exact hne (Fin.ext (by omega))
        let q1 : Fin (2 * (n + 1)) := ⟨(skipFin p' k1).1, by omega⟩
        let q2 : Fin (2 * (n + 1)) := ⟨(skipFin p' k2).1, by omega⟩
        have hq_ne : q1 ≠ q2 := by
          intro hq
          have hv : (skipFin p' k1).1 = (skipFin p' k2).1 := congrArg Fin.val hq
          exact hk_ne (skipFin_inj p' (Fin.ext hv))
        let x : Vec (2 * (n + 1)) := vxor (unitVec (2 * (n + 1)) q1) (unitVec (2 * (n + 1)) q2)
        have hx_G' : matVecMul G' x = vzero (n + 1) := by
          funext ⟨r, hr⟩
          cases r with
          | zero =>
              change vdot (G' ⟨0, Nat.zero_lt_succ n⟩) x = false
              rw [hG'_row0, vdot_vxor_two_units]; rfl
          | succ i =>
              have hi : i < n := by omega
              change vdot (G' ⟨i + 1, Nat.succ_lt_succ hi⟩) x = false
              rw [hG'_row_succ ⟨i, hi⟩, vdot_vxor_two_units]
              have hget1 : S[j1.1] = Y k1 := matToList_get Y j1.1 hj1
              have hget2 : S[j2.1] = Y k2 := matToList_get Y j2.1 hj2
              have hsame : Y k1 ⟨i, hi⟩ = Y k2 ⟨i, hi⟩ :=
                congrFun (hget1.symm.trans (heq.trans hget2)) ⟨i, hi⟩
              change xor (Y k1 ⟨i, hi⟩) (Y k2 ⟨i, hi⟩) = false
              rw [hsame]; cases Y k2 ⟨i, hi⟩ <;> rfl
        have hx_nz : x ≠ vzero (2 * (n + 1)) := by
          intro h0
          have h := congrFun h0 q1
          dsimp [x, vxor, unitVec, vzero] at h
          rw [beqFin_self, (beqFin_false_iff q1 q2).mpr hq_ne] at h; cases h
        have hge4 := hd4 x (hker_G'_to_CG x hx_G') hx_nz
        have hw2 : vweight x = 2 := vweight_vxor_two_units q1 q2 hq_ne
        omega
    exact ⟨S, hlen, hred, hrep⟩

/-- Universal minimum-distance theorem (Theorem 2, k = 0 minimality):
    if 2n + 1 is the minimum pure-cubic parity-set length for T, then EVERY [2n+2, n+1]
    self-dual code C realizing T at ANY puncture coordinate p automatically has d(C) >= 4. -/
theorem universal_d4_of_minimal_tight {n : Nat} (T : Alt3Form n)
    (hmin : ∀ S' : List (Vec n), RepresentsPureCubic S' T → 2 * n + 1 ≤ S'.length)
    (C : SelfDualCode (n + 1)) (p : Fin (2 * (n + 1))) (W : Fin n → Vec (n + 1))
    (hp : ∀ i : Fin n, rowCombo C.G (W i) p = false)
    (hform : ∀ a b c : Fin n, codeForm C.G (W a) (W b) (W c) = T.eval a b c) :
    C.HasMinDistGe4 := by
  let p' : Fin ((2 * n + 1) + 1) := ⟨p.1, by omega⟩
  let Y : Mat (2 * n + 1) n := fun j i => rowCombo C.G (W i) ⟨(skipFin p' j).1, by omega⟩
  let S : List (Vec n) := matToList Y
  have hsd := self_dual_subspace_to_parity_set C p W hp
  have hlen : S.length = 2 * n + 1 := hsd.1
  have hrep : RepresentsPureCubic S T :=
    ⟨hsd.2.1, fun a b c => by rw [hsd.2.2 a b c, hform a b c]⟩
  have hred : IsReducedParityList S :=
    minimal_parity_list_is_reduced hrep (fun S' h' => by rw [hlen]; exact hmin S' h')
  intro x hx hnz
  rcases self_dual_contains_vone C with ⟨c1, hc1⟩
  have heven : vweight x % 2 = 0 := by
    have h0 : vdot (vone (2 * (n + 1))) x = false := by
      rw [← hc1, vdot_rowCombo_left, hx]
      dsimp [vdot, vzero]; rw [xorFin_congr (n + 1) (fun _ => Bool.and_false _), xorFin_false]
    rw [vdot_one_left, xorFin_eq_countFin_mod2] at h0
    change Nat.beq (vweight x % 2) 1 = false at h0
    cases hm : vweight x % 2 with
    | zero => rfl
    | succ r =>
        have hr : r = 0 := by omega
        rw [hr] at hm; rw [hm] at h0; exact Bool.noConfusion h0
  have hpos : 0 < vweight x := by
    cases hw : vweight x with
    | succ _ => omega
    | zero =>
        exfalso; apply hnz; funext j
        cases hxj : x j with
        | false => rfl
        | true =>
            have hle := countFin_le (2 * (n + 1)) (fun q => beqFin q j) x (fun q hq => by
              rw [(beqFin_true_iff q j).mp hq]; exact hxj)
            rw [countFin_delta] at hle; change countFin (2 * (n + 1)) x = 0 at hw; omega
  by_cases h2 : vweight x = 2
  · exfalso
    rcases vweight_two_indices x h2 with ⟨q1, q2, hqne, hq1, hq2, hall⟩
    have hrow_eq : ∀ i : Fin n, rowCombo C.G (W i) q1 = rowCombo C.G (W i) q2 := by
      intro i
      have horth : vdot (rowCombo C.G (W i)) x = false := by
        rw [vdot_rowCombo_left, hx]
        dsimp [vdot, vzero]; rw [xorFin_congr (n + 1) (fun _ => Bool.and_false _), xorFin_false]
      dsimp [vdot] at horth
      rw [xorFin_support_two _ x q1 q2 hqne hq1 hq2 hall] at horth
      cases h1 : rowCombo C.G (W i) q1 <;> cases h2' : rowCombo C.G (W i) q2 <;>
        rw [h1, h2'] at horth <;> first | rfl | cases horth
    by_cases hq1p : q1 = p
    · subst hq1p
      have hq2' : (⟨q2.1, by omega⟩ : Fin ((2 * n + 1) + 1)) ≠ p' := fun h =>
        hqne (Fin.ext (congrArg Fin.val h).symm)
      rcases exists_skipFin_eq p' ⟨q2.1, by omega⟩ hq2' with ⟨k, hk⟩
      let idx : Fin S.length := ⟨2 * n + 1 - 1 - k.1, by omega⟩
      apply hred.1 idx
      have hget : S[idx.1] = Y ⟨2 * n + 1 - 1 - idx.1, by omega⟩ :=
        matToList_get Y idx.1 (by omega)
      have hk_eq : (⟨2 * n + 1 - 1 - idx.1, by omega⟩ : Fin (2 * n + 1)) = k := Fin.ext (by dsimp [idx]; omega)
      rw [hget, hk_eq]
      funext i
      dsimp [Y, vzero]
      have hq2_eq : skipFin p' k = q2 := Fin.ext (congrArg Fin.val hk)
      rw [hq2_eq, ← hrow_eq i, hp i]
    · by_cases hq2p : q2 = p
      · subst hq2p
        have hq1' : (⟨q1.1, by omega⟩ : Fin ((2 * n + 1) + 1)) ≠ p' := fun h =>
          hq1p (Fin.ext (congrArg Fin.val h))
        rcases exists_skipFin_eq p' ⟨q1.1, by omega⟩ hq1' with ⟨k, hk⟩
        let idx : Fin S.length := ⟨2 * n + 1 - 1 - k.1, by omega⟩
        apply hred.1 idx
        have hget : S[idx.1] = Y ⟨2 * n + 1 - 1 - idx.1, by omega⟩ :=
          matToList_get Y idx.1 (by omega)
        have hk_eq : (⟨2 * n + 1 - 1 - idx.1, by omega⟩ : Fin (2 * n + 1)) = k := Fin.ext (by dsimp [idx]; omega)
        rw [hget, hk_eq]
        funext i
        dsimp [Y, vzero]
        have hq1_eq : skipFin p' k = q1 := Fin.ext (congrArg Fin.val hk)
        rw [hq1_eq, hrow_eq i, hp i]
      · have hq1' : (⟨q1.1, by omega⟩ : Fin ((2 * n + 1) + 1)) ≠ p' := fun h =>
          hq1p (Fin.ext (congrArg Fin.val h))
        have hq2' : (⟨q2.1, by omega⟩ : Fin ((2 * n + 1) + 1)) ≠ p' := fun h =>
          hq2p (Fin.ext (congrArg Fin.val h))
        rcases exists_skipFin_eq p' ⟨q1.1, by omega⟩ hq1' with ⟨k1, hk1⟩
        rcases exists_skipFin_eq p' ⟨q2.1, by omega⟩ hq2' with ⟨k2, hk2⟩
        have hkne : k1 ≠ k2 := by
          intro h; subst h
          have hv : q1.1 = q2.1 := (congrArg Fin.val hk1).symm.trans (congrArg Fin.val hk2)
          exact hqne (Fin.ext hv)
        let idx1 : Fin S.length := ⟨2 * n + 1 - 1 - k1.1, by omega⟩
        let idx2 : Fin S.length := ⟨2 * n + 1 - 1 - k2.1, by omega⟩
        have hidx_ne : idx1 ≠ idx2 := by
          intro h
          have hv : 2 * n + 1 - 1 - k1.1 = 2 * n + 1 - 1 - k2.1 := congrArg Fin.val h
          exact hkne (Fin.ext (by omega))
        apply hred.2 idx1 idx2 hidx_ne
        have hget1 : S[idx1.1] = Y ⟨2 * n + 1 - 1 - idx1.1, by omega⟩ :=
          matToList_get Y idx1.1 (by omega)
        have hget2 : S[idx2.1] = Y ⟨2 * n + 1 - 1 - idx2.1, by omega⟩ :=
          matToList_get Y idx2.1 (by omega)
        have hk1_eq : (⟨2 * n + 1 - 1 - idx1.1, by omega⟩ : Fin (2 * n + 1)) = k1 := Fin.ext (by dsimp [idx1]; omega)
        have hk2_eq : (⟨2 * n + 1 - 1 - idx2.1, by omega⟩ : Fin (2 * n + 1)) = k2 := Fin.ext (by dsimp [idx2]; omega)
        rw [hget1, hget2, hk1_eq, hk2_eq]
        funext i; dsimp [Y]
        have hq1_eq : skipFin p' k1 = q1 := Fin.ext (congrArg Fin.val hk1)
        have hq2_eq : skipFin p' k2 = q2 := Fin.ext (congrArg Fin.val hk2)
        rw [hq1_eq, hq2_eq, hrow_eq i]
  · omega

end SeamIsotropy
