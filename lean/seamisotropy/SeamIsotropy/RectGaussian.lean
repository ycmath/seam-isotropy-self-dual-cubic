/-
  SeamIsotropy.RectGaussian — Constructive rectangular F_2 systematic kernel-basis
  elimination, rank-nullity, and deterministic free-column witnesses (choice-free).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace

namespace SeamIsotropy

/-! ### 1. Rectangular F_2 matrix algebra -/

def zeroMat (m n : Nat) : Mat m n := fun _ _ => false
def idMat (n : Nat) : Mat n n := fun i j => beqFin i j
def matTrans {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i

def matVecMul {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m :=
  fun i => xorFin n (fun j => A i j && x j)

def matMulRect {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => xorFin k (fun r => A i r && B r j)

theorem matVecMul_zero {m n : Nat} (A : Mat m n) :
    matVecMul A (vzero n) = vzero m := by
  funext i
  dsimp [matVecMul, vzero]
  have h : ∀ j : Fin n, (A i j && false) = false := fun j => Bool.and_false (A i j)
  rw [xorFin_congr n h, xorFin_false]

theorem matVecMul_vxor {m n : Nat} (A : Mat m n) (x y : Vec n) :
    matVecMul A (vxor x y) = vxor (matVecMul A x) (matVecMul A y) := by
  funext i
  dsimp [matVecMul, vxor]
  have h : ∀ j : Fin n, (A i j && xor (x j) (y j)) = xor (A i j && x j) (A i j && y j) := by
    intro j; cases A i j <;> cases x j <;> cases y j <;> rfl
  rw [xorFin_congr n h, xorFin_xor]

theorem matVecMul_id {n : Nat} (x : Vec n) : matVecMul (idMat n) x = x := by
  funext i
  dsimp [matVecMul, idMat]
  exact xorFin_delta_left n i x

theorem matMulRect_id_left {m n : Nat} (A : Mat m n) :
    matMulRect (idMat m) A = A := by
  funext i j
  dsimp [matMulRect, idMat]
  exact xorFin_delta_left m i (fun r => A r j)

theorem matMulRect_id_right {m n : Nat} (A : Mat m n) :
    matMulRect A (idMat n) = A := by
  funext i j
  dsimp [matMulRect, idMat]
  exact xorFin_delta_right j (fun r => A i r)

theorem matMulRect_vec {m k n : Nat} (A : Mat m k) (B : Mat k n) (x : Vec n) :
    matVecMul (matMulRect A B) x = matVecMul A (matVecMul B x) := by
  funext i
  dsimp [matVecMul, matMulRect]
  have hl : ∀ j : Fin n, (xorFin k (fun r => A i r && B r j) && x j) =
      xorFin k (fun r => A i r && (B r j && x j)) := by
    intro j
    rw [← xorFin_and_right]
    exact xorFin_congr k (fun r => Bool.and_assoc _ _ _)
  have hr : ∀ r : Fin k, (A i r && xorFin n (fun j => B r j && x j)) =
      xorFin n (fun j => A i r && (B r j && x j)) := by
    intro r
    rw [← xorFin_and_left]
  rw [xorFin_congr n hl, xorFin_swap, xorFin_congr k (fun r => (hr r).symm)]

theorem matMulRect_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    matMulRect (matMulRect A B) C = matMulRect A (matMulRect B C) := by
  funext i j
  exact congrFun (matMulRect_vec A B (fun r => C r j)) i

/-! ### 2. Index skipping and injective support lower bound -/

def skipFin {k : Nat} (j0 : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.1 < j0.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

theorem skipFin_ne {k : Nat} (j0 : Fin (k + 1)) (j : Fin k) :
    skipFin j0 j ≠ j0 := by
  dsimp [skipFin]
  by_cases h : j.1 < j0.1
  · simp only [h, ite_true]
    intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · simp only [h, ite_false]
    intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega

theorem skipFin_inj {k : Nat} (j0 : Fin (k + 1)) {j1 j2 : Fin k}
    (h : skipFin j0 j1 = skipFin j0 j2) : j1 = j2 := by
  dsimp [skipFin] at h
  by_cases h1 : j1.1 < j0.1 <;> by_cases h2 : j2.1 < j0.1
  · simp only [h1, h2, ite_true] at h
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv
  · simp only [h1, h2, ite_true, ite_false] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · simp only [h1, h2, ite_true, ite_false] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · simp only [h1, h2, ite_false] at h
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)

theorem xorFin_skip : (k : Nat) → (j0 : Fin (k + 1)) → (f : Fin (k + 1) → Bool) →
    xorFin (k + 1) f = xor (f j0) (xorFin k (fun j => f (skipFin j0 j)))
  | 0, j0, f => by
      have hj0 : j0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hj0
      dsimp [xorFin]
      rw [Bool.false_xor, Bool.xor_false]
  | k + 1, j0, f => by
      by_cases hlast : j0.1 = k + 1
      · have hj0 : j0 = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
        subst hj0
        have hsub : ∀ j : Fin (k + 1), skipFin ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j =
            ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
          intro j; dsimp [skipFin]
          have hlt : j.1 < k + 1 := j.2
          simp only [hlt, ite_true]
        calc xorFin (k + 2) f
            = xor (xorFin (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                  (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := rfl
          _ = xor (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
                  (xorFin (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := Bool.xor_comm _ _
          _ = xor (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
                  (xorFin (k + 1) (fun j => f (skipFin ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j))) := by
                rw [xorFin_congr (k + 1) (fun j => (congrArg f (hsub j)).symm)]
      · have hjlt : j0.1 < k + 1 := by omega
        let j0' : Fin (k + 1) := ⟨j0.1, hjlt⟩
        have htop : skipFin j0 ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
          dsimp [skipFin]
          have hnot : ¬ (k < j0.1) := by omega
          simp only [hnot, ite_false]
        have hinit : ∀ j : Fin k,
            skipFin j0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
            ⟨(skipFin j0' j).1, Nat.lt_succ_of_lt (skipFin j0' j).2⟩ := by
          intro j
          dsimp [skipFin, j0']
          by_cases hlt : j.1 < j0.1
          · simp only [hlt, ite_true]
          · simp only [hlt, ite_false]
        have ih := xorFin_skip k j0' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        have hjeq : (⟨j0'.1, Nat.lt_succ_of_lt j0'.2⟩ : Fin (k + 2)) = j0 := Fin.ext rfl
        calc xorFin (k + 2) f
            = xor (xorFin (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                  (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := rfl
          _ = xor (xor (f ⟨j0'.1, Nat.lt_succ_of_lt j0'.2⟩)
                       (xorFin k (fun j => f ⟨(skipFin j0' j).1, Nat.lt_succ_of_lt (skipFin j0' j).2⟩)))
                  (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := by rw [ih]
          _ = xor (f j0)
                  (xor (xorFin k (fun j => f (skipFin j0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
                       (f (skipFin j0 ⟨k, Nat.lt_succ_self k⟩))) := by
                rw [hjeq, htop, xorFin_congr k (fun j => (congrArg f (hinit j)).symm), Bool.xor_assoc]
          _ = xor (f j0) (xorFin (k + 1) (fun j => f (skipFin j0 j))) := rfl

theorem countFin_clear_true : (n : Nat) → (a : Fin n) → (v : Vec n) → v a = true →
    countFin n v = countFin n (fun i => cond (beqFin i a) false (v i)) + 1
  | 0, a, _, _ => Fin.elim0 a
  | n + 1, a, v, hva => by
      dsimp [countFin]
      by_cases halast : a.1 = n
      · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext halast
        subst ha
        have hinit : ∀ i : Fin n,
            cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ⟨n, Nat.lt_succ_self n⟩)
                 false (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = v ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
          intro i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          rw [(beqFin_false_iff _ _).mpr hne]; rfl
        rw [countFin_congr n hinit, hva, beqFin_self]
        rfl
      · have halt : a.1 < n := by omega
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
          intro heq; exact halast (congrArg Fin.val heq).symm
        rw [(beqFin_false_iff _ _).mpr hne]
        have ih := countFin_clear_true n ⟨a.1, halt⟩
          (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hva
        have hsub : countFin n (fun i : Fin n =>
            cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) a) false
                 (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
            countFin n (fun i : Fin n =>
              cond (beqFin i ⟨a.1, halt⟩) false (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := rfl
        change countFin n (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + cond (v ⟨n, Nat.lt_succ_self n⟩) 1 0 =
               (countFin n (fun i => cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) a) false
                 (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) + cond (v ⟨n, Nat.lt_succ_self n⟩) 1 0) + 1
        rw [hsub, ih]; omega

theorem countFin_ge_of_inj : (k n : Nat) → (g : Fin k → Fin n) →
    (∀ j1 j2, g j1 = g j2 → j1 = j2) →
    (v : Vec n) → (∀ j, v (g j) = true) → k ≤ countFin n v
  | 0,     _, _, _,    _, _  => Nat.zero_le _
  | k + 1, n, g, hinj, v, hv => by
      let a := g ⟨k, Nat.lt_succ_self k⟩
      let v' : Vec n := fun i => cond (beqFin i a) false (v i)
      have hclear := countFin_clear_true n a v (hv ⟨k, Nat.lt_succ_self k⟩)
      have hv' : ∀ j : Fin k, v' (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = true := by
        intro j
        dsimp [v']
        have hne : g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≠ a := by
          intro heq
          have hj := hinj ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ⟨k, Nat.lt_succ_self k⟩ heq
          have hval := congrArg Fin.val hj; dsimp only at hval; omega
        rw [(beqFin_false_iff _ _).mpr hne]
        exact hv ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hinj' : ∀ j1 j2 : Fin k,
          g ⟨j1.1, Nat.lt_succ_of_lt j1.2⟩ = g ⟨j2.1, Nat.lt_succ_of_lt j2.2⟩ → j1 = j2 := by
        intro j1 j2 heq
        have h := hinj ⟨j1.1, Nat.lt_succ_of_lt j1.2⟩ ⟨j2.1, Nat.lt_succ_of_lt j2.2⟩ heq
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext hv
      have ih := countFin_ge_of_inj k n (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hinj' v' hv'
      dsimp only [v'] at ih
      rw [hclear]; omega

theorem countFin_set_true : (n : Nat) → (a : Fin n) → (v : Vec n) → v a = false →
    countFin n (fun i => cond (beqFin i a) true (v i)) = countFin n v + 1 := by
  intro n a v hfa
  let w : Vec n := fun i => cond (beqFin i a) true (v i)
  have hwa : w a = true := by dsimp [w]; rw [beqFin_self]; rfl
  have hclear := countFin_clear_true n a w hwa
  have heq : (fun i => cond (beqFin i a) false (w i)) = v := by
    funext i
    dsimp [w]
    cases hb : beqFin i a
    · rfl
    · have hia := (beqFin_true_iff i a).mp hb
      subst hia; exact hfa.symm
  rw [heq] at hclear
  exact hclear

/-! ### 3. Constructive RREF KernelCert and Rank-Nullity -/

structure KernelCert (m n : Nat) (A : Mat m n) where
  rank : Nat
  free : Nat
  size_eq : rank + free = n
  rank_le_rows : rank ≤ m
  basis : Mat n free
  coord : Mat free n
  isPivot : Fin n → Bool
  freeCols : Fin free → Fin n
  pivot_count : countFin n isPivot = rank
  freeCols_inj : ∀ j1 j2, freeCols j1 = freeCols j2 → j1 = j2
  freeCols_not_pivot : ∀ j, isPivot (freeCols j) = false
  coord_def : ∀ j i, coord j i = beqFin i (freeCols j)
  basis_free_diag : ∀ j1 j2, basis (freeCols j1) j2 = beqFin j1 j2
  basis_support_pivot : ∀ i j, basis i j = true → i = freeCols j ∨ isPivot i = true
  kernel_sound : matMulRect A basis = zeroMat m free
  kernel_complete : ∀ z : Vec n, matVecMul A z = vzero m →
      matVecMul basis (matVecMul coord z) = z
  coord_left_inverse : matMulRect coord basis = idMat free

def kernelCertZero (n : Nat) (A : Mat 0 n) : KernelCert 0 n A where
  rank := 0
  free := n
  size_eq := Nat.zero_add n
  rank_le_rows := Nat.le_refl 0
  basis := idMat n
  coord := idMat n
  isPivot := fun _ => false
  freeCols := fun j => j
  pivot_count := countFin_false n
  freeCols_inj := fun _ _ h => h
  freeCols_not_pivot := fun _ => rfl
  coord_def := fun j i => beqFin_comm j i
  basis_free_diag := fun _ _ => rfl
  basis_support_pivot := fun i j h => Or.inl ((beqFin_true_iff i j).mp h)
  kernel_sound := by funext i; exact Fin.elim0 i
  kernel_complete := fun z _ => by rw [matVecMul_id, matVecMul_id]
  coord_left_inverse := matMulRect_id_left (idMat n)

def extendKernelCert {m n : Nat} (A : Mat (m + 1) n)
    (kc : KernelCert m n (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) :
    KernelCert (m + 1) n A := by
  rcases kc with ⟨rank, free, size_eq, rank_le_rows, basis, coord, isPivot, freeCols,
                  pivot_count, freeCols_inj, freeCols_not_pivot, coord_def,
                  basis_free_diag, basis_support_pivot, kernel_sound,
                  kernel_complete, coord_left_inverse⟩
  let r : Vec n := A ⟨m, Nat.lt_succ_self m⟩
  let s : Vec free := fun j => xorFin n (fun i => r i && basis i j)
  cases hs : findFin free s with
  | none =>
      exact
        { rank := rank
          free := free
          size_eq := size_eq
          rank_le_rows := Nat.le_succ_of_le rank_le_rows
          basis := basis
          coord := coord
          isPivot := isPivot
          freeCols := freeCols
          pivot_count := pivot_count
          freeCols_inj := freeCols_inj
          freeCols_not_pivot := freeCols_not_pivot
          coord_def := coord_def
          basis_free_diag := basis_free_diag
          basis_support_pivot := basis_support_pivot
          kernel_sound := by
            funext i j
            by_cases hilt : i.1 < m
            · exact congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) j
            · have him : i.1 = m := by omega
              have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
              subst hi
              exact findFin_none free s hs j
          kernel_complete := fun z hz => by
            apply kernel_complete z
            funext i
            exact congrFun hz ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          coord_left_inverse := coord_left_inverse }
  | some j0 =>
      cases free with
      | zero => exact Fin.elim0 j0
      | succ k =>
          have hs0 : s j0 = true := findFin_some (k + 1) s j0 hs
          let newBasis : Mat n k := fun i j =>
            let j' := skipFin j0 j
            cond (s j') (xor (basis i j') (basis i j0)) (basis i j')
          let newFreeCols : Fin k → Fin n := fun j => freeCols (skipFin j0 j)
          let newCoord : Mat k n := fun j i => beqFin i (newFreeCols j)
          let newIsPivot : Fin n → Bool := fun i => cond (beqFin i (freeCols j0)) true (isPivot i)
          have hdiag_new : ∀ j1 j2 : Fin k, newBasis (newFreeCols j1) j2 = beqFin j1 j2 := by
            intro j1 j2
            dsimp [newBasis, newFreeCols]
            have h0 : basis (freeCols (skipFin j0 j1)) j0 = false := by
              rw [basis_free_diag]
              exact (beqFin_false_iff _ _).mpr (skipFin_ne j0 j1)
            have h1 : basis (freeCols (skipFin j0 j1)) (skipFin j0 j2) = beqFin j1 j2 := by
              rw [basis_free_diag]
              cases hb : beqFin j1 j2
              · apply (beqFin_false_iff _ _).mpr
                intro heq
                have hj := skipFin_inj j0 heq
                rw [(beqFin_true_iff _ _).mpr hj] at hb; cases hb
              · have hj := (beqFin_true_iff j1 j2).mp hb
                subst hj; exact beqFin_self _
            rw [h0, h1, Bool.xor_false]
            cases s (skipFin j0 j2) <;> rfl
          exact
            { rank := rank + 1
              free := k
              size_eq := by omega
              rank_le_rows := Nat.succ_le_succ rank_le_rows
              basis := newBasis
              coord := newCoord
              isPivot := newIsPivot
              freeCols := newFreeCols
              pivot_count := by
                dsimp [newIsPivot]
                rw [countFin_set_true n (freeCols j0) isPivot (freeCols_not_pivot j0), pivot_count]
              freeCols_inj := fun j1 j2 heq =>
                skipFin_inj j0 (freeCols_inj _ _ heq)
              freeCols_not_pivot := fun j => by
                dsimp [newIsPivot, newFreeCols]
                have hne : freeCols (skipFin j0 j) ≠ freeCols j0 :=
                  fun heq => skipFin_ne j0 j (freeCols_inj _ _ heq)
                rw [(beqFin_false_iff _ _).mpr hne]
                exact freeCols_not_pivot (skipFin j0 j)
              coord_def := fun _ _ => rfl
              basis_free_diag := hdiag_new
              basis_support_pivot := fun i j hij => by
                dsimp [newBasis, newFreeCols, newIsPivot] at hij ⊢
                cases hsj : s (skipFin j0 j)
                · rw [hsj] at hij; dsimp [cond] at hij
                  rcases basis_support_pivot i (skipFin j0 j) hij with rfl | hpiv
                  · exact Or.inl rfl
                  · right; cases beqFin i (freeCols j0) <;> simp [cond, hpiv]
                · rw [hsj] at hij; dsimp [cond] at hij
                  cases hb1 : basis i (skipFin j0 j) <;> cases hb2 : basis i j0
                  · rw [hb1, hb2] at hij; cases hij
                  · rcases basis_support_pivot i j0 hb2 with rfl | hpiv
                    · right; rw [beqFin_self]; rfl
                    · right; cases beqFin i (freeCols j0) <;> simp [cond, hpiv]
                  · rcases basis_support_pivot i (skipFin j0 j) hb1 with rfl | hpiv
                    · exact Or.inl rfl
                    · right; cases beqFin i (freeCols j0) <;> simp [cond, hpiv]
                  · rw [hb1, hb2] at hij; cases hij
              kernel_sound := by
                funext i j
                dsimp [matMulRect, newBasis, zeroMat]
                by_cases hilt : i.1 < m
                · have h1 := congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) (skipFin j0 j)
                  have h2 := congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) j0
                  dsimp [matMulRect, zeroMat] at h1 h2
                  cases hsj : s (skipFin j0 j)
                  · dsimp [cond]; exact h1
                  · dsimp [cond]
                    have hx : ∀ c : Fin n,
                        (A i c && xor (basis c (skipFin j0 j)) (basis c j0)) =
                        xor (A i c && basis c (skipFin j0 j)) (A i c && basis c j0) := by
                      intro c; cases A i c <;> cases basis c (skipFin j0 j) <;> cases basis c j0 <;> rfl
                    rw [xorFin_congr n hx, xorFin_xor]
                    have hi_eq : A i = A ⟨(⟨i.1, hilt⟩ : Fin m).1, Nat.lt_succ_of_lt hilt⟩ := rfl
                    rw [hi_eq, h1, h2]; rfl
                · have him : i.1 = m := by omega
                  have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
                  subst hi
                  cases hsj : s (skipFin j0 j)
                  · dsimp [cond]; exact hsj
                  · dsimp [cond]
                    have hx : ∀ c : Fin n,
                        (r c && xor (basis c (skipFin j0 j)) (basis c j0)) =
                        xor (r c && basis c (skipFin j0 j)) (r c && basis c j0) := by
                      intro c; cases r c <;> cases basis c (skipFin j0 j) <;> cases basis c j0 <;> rfl
                    change xorFin n (fun c => r c && xor (basis c (skipFin j0 j)) (basis c j0)) = false
                    rw [xorFin_congr n hx, xorFin_xor]
                    change xor (s (skipFin j0 j)) (s j0) = false
                    rw [hsj, hs0]; rfl
              kernel_complete := fun z hz => by
                have hz_prev : matVecMul (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩) z = vzero m := by
                  funext i; exact congrFun hz ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                have hrepr0 := kernel_complete z hz_prev
                have hcoord' : ∀ a : Fin (k + 1), matVecMul coord z a = z (freeCols a) := by
                  intro a
                  dsimp [matVecMul]
                  rw [xorFin_congr n (fun i => congrArg (fun b => b && z i) (coord_def a i))]
                  have hcomm : ∀ i : Fin n, (beqFin i (freeCols a) && z i) = (beqFin (freeCols a) i && z i) := by
                    intro i; rw [beqFin_comm]
                  rw [xorFin_congr n hcomm, xorFin_delta_left]
                have hrepr : ∀ i : Fin n,
                    xorFin (k + 1) (fun a => basis i a && z (freeCols a)) = z i := by
                  intro i
                  have hri : xorFin (k + 1) (fun a => basis i a && matVecMul coord z a) = z i :=
                    congrFun hrepr0 i
                  rw [xorFin_congr (k + 1) (fun a => congrArg (fun b => basis i a && b) (hcoord' a))] at hri
                  exact hri
                have hrz : xorFin n (fun i => r i && z i) = false :=
                  congrFun hz ⟨m, Nat.lt_succ_self m⟩
                have hrz_exp : xorFin (k + 1) (fun a => s a && z (freeCols a)) = false := by
                  have hsub : ∀ i : Fin n, (r i && z i) =
                      xorFin (k + 1) (fun a => (r i && basis i a) && z (freeCols a)) := by
                    intro i
                    rw [← hrepr i, ← xorFin_and_left]
                    exact xorFin_congr (k + 1) (fun a => (Bool.and_assoc _ _ _).symm)
                  rw [xorFin_congr n hsub, xorFin_swap] at hrz
                  have hs_eq : ∀ a : Fin (k + 1),
                      xorFin n (fun i => (r i && basis i a) && z (freeCols a)) =
                      (s a && z (freeCols a)) := fun a => xorFin_and_right n _ _
                  rw [xorFin_congr (k + 1) hs_eq] at hrz
                  exact hrz
                rw [xorFin_skip k j0, hs0, Bool.true_and] at hrz_exp
                have hzj0 : z (freeCols j0) =
                    xorFin k (fun j => s (skipFin j0 j) && z (newFreeCols j)) := by
                  cases h1 : z (freeCols j0) <;>
                    cases h2 : xorFin k (fun j => s (skipFin j0 j) && z (newFreeCols j)) <;>
                    rw [h1, h2] at hrz_exp <;> first | rfl | cases hrz_exp
                funext i
                have hnewCoord_z : ∀ j : Fin k, matVecMul newCoord z j = z (newFreeCols j) := by
                  intro j
                  dsimp [matVecMul, newCoord]
                  have hcomm : ∀ c : Fin n, (beqFin c (newFreeCols j) && z c) = (beqFin (newFreeCols j) c && z c) := by
                    intro c; rw [beqFin_comm]
                  rw [xorFin_congr n hcomm, xorFin_delta_left]
                change xorFin k (fun j => newBasis i j && matVecMul newCoord z j) = z i
                rw [xorFin_congr k (fun j => congrArg (fun b => newBasis i j && b) (hnewCoord_z j))]
                rw [← hrepr i, xorFin_skip k j0, hzj0]
                have hdist : (basis i j0 && xorFin k (fun j => s (skipFin j0 j) && z (newFreeCols j))) =
                    xorFin k (fun j => (s (skipFin j0 j) && basis i j0) && z (newFreeCols j)) := by
                  rw [← xorFin_and_left]
                  refine xorFin_congr k (fun j => ?_)
                  cases basis i j0 <;> cases s (skipFin j0 j) <;> cases z (newFreeCols j) <;> rfl
                rw [hdist, ← xorFin_xor]
                refine xorFin_congr k (fun j => ?_)
                dsimp [newBasis, newFreeCols]
                cases s (skipFin j0 j) <;> cases basis i (skipFin j0 j) <;>
                  cases basis i j0 <;> cases z (freeCols (skipFin j0 j)) <;> rfl
              coord_left_inverse := by
                funext j1 j2
                dsimp [matMulRect, newCoord, idMat]
                have hcomm : ∀ i : Fin n, (beqFin i (newFreeCols j1) && newBasis i j2) =
                    (beqFin (newFreeCols j1) i && newBasis i j2) := by
                  intro i; rw [beqFin_comm]
                rw [xorFin_congr n hcomm, xorFin_delta_left]
                exact hdiag_new j1 j2 }

def rref_kernel_basis : {m n : Nat} → (A : Mat m n) → KernelCert m n A
  | 0,     n, A => kernelCertZero n A
  | _ + 1, _, A => extendKernelCert A (rref_kernel_basis (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

def matRank {m n : Nat} (A : Mat m n) : Nat := (rref_kernel_basis A).rank

def matNullity {m n : Nat} (A : Mat m n) : Nat := (rref_kernel_basis A).free

theorem rank_nullity_rect {m n : Nat} (A : Mat m n) :
    matRank A + matNullity A = n ∧ matRank A ≤ m :=
  ⟨(rref_kernel_basis A).size_eq, (rref_kernel_basis A).rank_le_rows⟩

/-- Every matrix product A * B has rank at most the number of rows of B (equivalently
    ker(B) <= ker(A * B) implies nullity(A * B) >= nullity(B), so rank(A * B) <= rank(B)).
    In particular, any rank bound on B transfers cleanly via kernel inclusion! -/
theorem rank_le_of_kernel_sub {m1 m2 n : Nat} (A : Mat m1 n) (B : Mat m2 n)
    (hsub : ∀ z : Vec n, matVecMul B z = vzero m2 → matVecMul A z = vzero m1) :
    matRank A ≤ matRank B := by
  let kcA := rref_kernel_basis A
  let kcB := rref_kernel_basis B
  -- Map each basis column of kcB into Fin kcA.free via kcA.coord: injective!
  let M : Mat kcA.free kcB.free := matMulRect kcA.coord kcB.basis
  have hM_inj : ∀ u : Vec kcB.free, matVecMul M u = vzero kcA.free → u = vzero kcB.free := by
    intro u hu
    let z := matVecMul kcB.basis u
    have hzB : matVecMul B z = vzero m2 := by
      dsimp [z]
      rw [← matMulRect_vec, kcB.kernel_sound]
      funext i; dsimp [matVecMul, zeroMat, vzero]
      rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
    have hzA : matVecMul A z = vzero m1 := hsub z hzB
    have hz_eq : matVecMul kcA.basis (matVecMul kcA.coord z) = z := kcA.kernel_complete z hzA
    have hcz : matVecMul kcA.coord z = vzero kcA.free := by
      dsimp [z]; rw [← matMulRect_vec]; exact hu
    rw [hcz, matVecMul_zero] at hz_eq
    have hu_eq : u = matVecMul kcB.coord z := by
      dsimp [z]; rw [← matMulRect_vec, kcB.coord_left_inverse, matVecMul_id]
    rw [hu_eq, ← hz_eq, matVecMul_zero]
  -- If kcB.free > kcA.free, M has a nonzero kernel vector, contradiction!
  have hfree_le : kcB.free ≤ kcA.free := by
    by_cases hgt : kcA.free < kcB.free
    · let kcM := rref_kernel_basis M
      have hfree_pos : 0 < kcM.free := by
        have h1 := kcM.size_eq
        have h2 := kcM.rank_le_rows
        omega
      let u0 : Vec kcB.free := fun i => kcM.basis i ⟨0, hfree_pos⟩
      have hu0_ker : matVecMul M u0 = vzero kcA.free := by
        funext r
        exact congrFun (congrFun kcM.kernel_sound r) ⟨0, hfree_pos⟩
      have hu0_zero : u0 = vzero kcB.free := hM_inj u0 hu0_ker
      have h1 : u0 (kcM.freeCols ⟨0, hfree_pos⟩) = true := by
        dsimp [u0]; rw [kcM.basis_free_diag]; exact beqFin_self _
      have h0 : u0 (kcM.freeCols ⟨0, hfree_pos⟩) = false := congrFun hu0_zero _
      rw [h1] at h0; cases h0
    · omega
  have hA := kcA.size_eq
  have hB := kcB.size_eq
  change kcA.rank ≤ kcB.rank
  omega

theorem matRank_mul_le_right {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matRank (matMulRect A B) ≤ matRank B := by
  apply rank_le_of_kernel_sub
  intro z hz
  rw [matMulRect_vec, hz, matVecMul_zero]

theorem matRank_le_cols {m n : Nat} (A : Mat m n) : matRank A ≤ n := by
  have h := (rref_kernel_basis A).size_eq
  dsimp [matRank]; omega

theorem matRank_le_rows {m n : Nat} (A : Mat m n) : matRank A ≤ m :=
  (rref_kernel_basis A).rank_le_rows

/-- Transpose rank inequality: rank(A^T) <= rank(A) (hence rank(A^T) = rank(A))! -/
theorem matRank_trans_le {m n : Nat} (A : Mat m n) :
    matRank (matTrans A) ≤ matRank A := by
  -- Factor A = U * V through the `rank` pivot columns of A? Even simpler:
  -- For every row i, A i = sum_{p pivot} A i p * R_p? Wait: kcA gives A * basis = 0,
  -- and any x in F_2^n decomposes as x = x_piv + basis * (coord * x)!
  -- Even cleaner: build the `rank` pivot indices explicitly from kcA.isPivot:
  -- A_sub (m x rank) has columns = pivot columns of A; then A^T = P * A_sub^T!
  -- Wait: for any z in ker(A_sub^T) (i.e. z^T A_sub = 0), let's show z^T A = 0!
  -- Proof: for any j in Fin n, column j of A is in span of pivot columns of A!
  -- Specifically, let e_j' = unitVec n j ^ (basis * coord * unitVec n j);
  -- then A * e_j' = A * unitVec n j (since A * basis = 0), AND e_j' is supported ONLY on pivot columns!
  let kc := rref_kernel_basis A
  let pivList : List (Fin n) := (List.finRange n).filter (fun i => kc.isPivot i)
  have hlen : pivList.length = kc.rank := by
    rw [← kc.pivot_count]
    -- prove (List.finRange n).filter f has length == countFin n f
    have hcnt : ∀ (k : Nat) (f : Fin k → Bool),
        ((List.finRange k).filter f).length = countFin k f := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro f
          rw [List.finRange_succ_last, List.filter_append, List.length_append]
          dsimp [countFin]
          rw [List.filter_map, List.length_map]
          have hih := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          have hcomp : (f ∘ Fin.castSucc) = (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := rfl
          rw [hcomp, hih]
          change countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                 (List.filter f [⟨k, Nat.lt_succ_self k⟩]).length =
                 countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                 cond (f ⟨k, Nat.lt_succ_self k⟩) 1 0
          cases hfk : f ⟨k, Nat.lt_succ_self k⟩ <;> simp [List.filter, hfk]
    exact hcnt n kc.isPivot
  -- Build A_piv : Mat kc.rank m whose row r is column (pivList[r]) of A!
  let A_piv : Mat kc.rank m := fun r i => A i (pivList.get ⟨r.1, by rw [hlen]; exact r.2⟩)
  have hsub : ∀ z : Vec m, matVecMul A_piv z = vzero kc.rank →
      matVecMul (matTrans A) z = vzero n := by
    intro z hz
    -- First, for every pivot column p (kc.isPivot p = true), (A^T z) p = 0:
    have hpiv_zero : ∀ p : Fin n, kc.isPivot p = true → xorFin m (fun i => A i p && z i) = false := by
      intro p hp
      have hmem : p ∈ pivList := List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
      rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
      have hr := congrFun hz ⟨idx.1, by rw [← hlen]; exact idx.2⟩
      dsimp [matVecMul, A_piv, vzero] at hr
      have hget : pivList[idx.1] = p := hidx
      rw [hget] at hr
      exact hr
    funext j
    -- Decompose e_j = e_j' ^ (kc.basis * kc.coord * e_j) where e_j' is supported only on pivot cols!
    let ej : Vec n := unitVec n j
    let bj : Vec n := matVecMul kc.basis (matVecMul kc.coord ej)
    let ej' : Vec n := vxor ej bj
    have hA_eq : matVecMul A ej' = matVecMul A ej := by
      dsimp [ej', bj]
      rw [matVecMul_vxor, ← matMulRect_vec, kc.kernel_sound]
      have hz0 : matVecMul (zeroMat m kc.free) (matVecMul kc.coord ej) = vzero m := by
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
      rw [hz0, vxor_zero_right]
    have hAej : ∀ i : Fin m, matVecMul A ej i = A i j := by
      intro i; dsimp [matVecMul, ej, unitVec]
      exact xorFin_delta_right j (fun c => A i c)
    -- Show ej' is supported ONLY on pivot columns:
    have hej'_piv : ∀ c : Fin n, ej' c = true → kc.isPivot c = true := by
      intro c hc
      cases hp : kc.isPivot c with
      | true => rfl
      | false =>
          -- If c is NOT a pivot column, wait: could c be a free column or neither?
          -- Wait: every non-pivot column is a free column because rank + free = n!
          -- Even simpler: if ej' c = true, then either ej c = true or bj c = true.
          -- For any free column freeCols a: bj (freeCols a) = (coord * ej) a = ej (freeCols a), so ej' (freeCols a) = false!
          -- And if c is NOT a free column AND NOT a pivot column? Let's show every c has isPivot c = true OR c in im(freeCols)!
          -- Wait: if c is NOT a pivot column and NOT a free column, then basis c a = false for all a (by basis_support_pivot),
          -- so bj c = false; what if c = j? Wait: unitVec n c is NOT in ker(A) unless A * e_c = 0, in which case
          -- kernel_complete gives basis * coord * e_c = e_c, contradicting bj c = false!
          -- Actually simpler: countFin n (isPivot || in_freeCols) = rank + free = n, so EVERY c is either pivot or freeCol!
          have hfree_or_piv : ∃ a : Fin kc.free, kc.freeCols a = c := by
            let inFree : Fin n → Bool := fun x =>
              match findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
              | some _ => true
              | none => false
            have hdisj : ∀ x : Fin n, kc.isPivot x = true → inFree x = false := by
              intro x hxp
              dsimp [inFree]
              cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
              | none => rfl
              | some a =>
                  have ha := (beqFin_true_iff _ _).mp
                    (findFin_some kc.free (fun b => beqFin (kc.freeCols b) x) a hf)
                  rw [← ha, kc.freeCols_not_pivot a] at hxp; cases hxp
            have hinFree_ge : kc.free ≤ countFin n inFree := by
              apply countFin_ge_of_inj kc.free n kc.freeCols kc.freeCols_inj
              intro a; dsimp [inFree]
              cases hf : findFin kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) with
              | some _ => rfl
              | none =>
                  have hno := findFin_none _ _ hf a
                  rw [beqFin_self] at hno; cases hno
            have hsum_or : ∀ (k : Nat) (f g : Fin k → Bool),
                (∀ x, f x = true → g x = false) →
                countFin k (fun x => f x || g x) = countFin k f + countFin k g := by
              intro k
              induction k with
              | zero => intro _ _ _; rfl
              | succ k ih =>
                  intro f g hd
                  dsimp [countFin]
                  rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                         (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                         (fun i hi => hd ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)]
                  cases hf : f ⟨k, Nat.lt_succ_self k⟩
                  · cases hg : g ⟨k, Nat.lt_succ_self k⟩ <;>
                      simp only [Bool.false_or, cond] <;> omega
                  · rw [hd ⟨k, Nat.lt_succ_self k⟩ hf]
                    simp only [Bool.true_or, cond]; omega
            have htot : countFin n (fun x => kc.isPivot x || inFree x) = n := by
              have h1 := hsum_or n kc.isPivot inFree hdisj
              have h2 := countFin_le_n n (fun x => kc.isPivot x || inFree x)
              have h3 := kc.pivot_count
              have h4 := kc.size_eq
              omega
            -- Since countFin = n, the predicate is true at c!
            have hall : ∀ (k : Nat) (f : Fin k → Bool), countFin k f = k → ∀ x : Fin k, f x = true := by
              intro k
              induction k with
              | zero => intro _ _ x; exact Fin.elim0 x
              | succ k ih =>
                  intro f hfk x
                  dsimp [countFin] at hfk
                  have hle := countFin_le_n k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  have htop : f ⟨k, Nat.lt_succ_self k⟩ = true := by
                    cases hlast : f ⟨k, Nat.lt_succ_self k⟩
                    · rw [hlast] at hfk; dsimp [cond] at hfk; omega
                    · rfl
                  have hlow : countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = k := by
                    rw [htop] at hfk; dsimp [cond] at hfk; omega
                  by_cases hlt : x.1 < k
                  · exact ih _ hlow ⟨x.1, hlt⟩
                  · have hxk : x.1 < k + 1 := x.2
                    have hval : x.1 = k := by omega
                    have hx : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
                    rw [hx]; exact htop
            have hc_or := hall n (fun x => kc.isPivot x || inFree x) htot c
            rw [hp, Bool.false_or] at hc_or
            dsimp [inFree] at hc_or
            cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) c) with
            | none => rw [hf] at hc_or; cases hc_or
            | some a => exact ⟨a, (beqFin_true_iff _ _).mp (findFin_some _ _ a hf)⟩
          rcases hfree_or_piv with ⟨a, ha⟩
          subst ha
          -- On freeCols a, bj (freeCols a) = ej (freeCols a), so ej' (freeCols a) = false!
          have hbj : bj (kc.freeCols a) = ej (kc.freeCols a) := by
            dsimp [bj, matVecMul]
            have h1 : ∀ b : Fin kc.free,
                (kc.basis (kc.freeCols a) b && xorFin n (fun r => kc.coord b r && ej r)) =
                (beqFin a b && xorFin n (fun r => kc.coord b r && ej r)) := by
              intro b; rw [kc.basis_free_diag]
            rw [xorFin_congr _ h1, xorFin_delta_left]
            have h2 : ∀ r : Fin n, (kc.coord a r && ej r) = (beqFin (kc.freeCols a) r && ej r) := by
              intro r; rw [kc.coord_def, beqFin_comm]
            rw [xorFin_congr _ h2, xorFin_delta_left]
          dsimp [ej', vxor] at hc
          rw [hbj] at hc
          cases he : ej (kc.freeCols a) <;> rw [he] at hc <;> cases hc
    -- Now compute (A^T z) j = xorFin m (fun i => A i j && z i)
    --   = xorFin m (fun i => (matVecMul A ej') i && z i)
    --   = xorFin n (fun c => ej' c && xorFin m (fun i => A i c && z i)) = false!
    dsimp [matVecMul, matTrans, vzero]
    have hstep1 : ∀ i : Fin m, (A i j && z i) =
        xorFin n (fun c => ej' c && (A i c && z i)) := by
      intro i
      rw [← hAej i, ← congrFun hA_eq i]
      dsimp [matVecMul]
      rw [← xorFin_and_right]
      exact xorFin_congr n (fun c => by cases A i c <;> cases ej' c <;> cases z i <;> rfl)
    rw [xorFin_congr m hstep1, xorFin_swap]
    have hzero_c : ∀ c : Fin n, xorFin m (fun i => ej' c && (A i c && z i)) = false := by
      intro c
      rw [xorFin_and_left]
      cases hec : ej' c
      · rfl
      · rw [Bool.true_and]; exact hpiv_zero c (hej'_piv c hec)
    rw [xorFin_congr n hzero_c, xorFin_false]
  have hrk := rank_le_of_kernel_sub (matTrans A) A_piv hsub
  have hle := matRank_le_rows A_piv
  change matRank (matTrans A) ≤ kc.rank
  omega

theorem matRank_trans {m n : Nat} (A : Mat m n) :
    matRank (matTrans A) = matRank A :=
  Nat.le_antisymm (matRank_trans_le A) (matRank_trans_le (matTrans A))

end SeamIsotropy
