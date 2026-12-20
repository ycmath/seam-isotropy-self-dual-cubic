/-
  SeamIsotropy.SliceRankGriesmer — Contraction matrix & Slice-Rank Weight Lemma
  (wt(Ya) >= rank(T(a)) + 2), Constructive Griesmer Bound over F_2, Theorem 4
  (Infinite Omega(n) Strict-Defect Family C^(k) = Tr_{F_{2^k}/F_2}(XYZ)),
  Mod-4 Parity Dichotomy, and Pure-Integer MacWilliams n = 6, 7 Obstructions
  (A_4 = 10 at t = 13 and A_4 in {9, 21} >= 9 at t = 15).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian
import SeamIsotropy.SelfDualEmbedding

namespace SeamIsotropy

/-! ### 1. Constructive enumeration and counting over F_2^n -/

/-- Prepend a Boolean bit b to a vector v in Vec k to form a vector in Vec (k + 1). -/
def vcons {k : Nat} (b : Bool) (v : Vec k) : Vec (k + 1) :=
  fun i => if h : i.1 < k then v ⟨i.1, h⟩ else b

/-- Constructive existential search over all 2^k vectors in Vec k (choice-free). -/
def existsVec : (k : Nat) → (Vec k → Bool) → Option (Vec k)
  | 0,     P => if P (vzero 0) then some (vzero 0) else none
  | k + 1, P =>
      match existsVec k (fun v => P (vcons false v)) with
      | some v => some (vcons false v)
      | none   =>
          match existsVec k (fun v => P (vcons true v)) with
          | some v => some (vcons true v)
          | none   => none

theorem existsVec_some : (k : Nat) → (P : Vec k → Bool) → (v : Vec k) →
    existsVec k P = some v → P v = true
  | 0, P, v, h => by
      dsimp [existsVec] at h
      cases hp : P (vzero 0) with
      | false => rw [hp] at h; cases h
      | true =>
          rw [hp] at h; cases h; exact hp
  | k + 1, P, v, h => by
      dsimp [existsVec] at h
      cases h0 : existsVec k (fun w => P (vcons false w)) with
      | some w =>
          rw [h0] at h; cases h
          exact existsVec_some k (fun w => P (vcons false w)) w h0
      | none =>
          rw [h0] at h
          cases h1 : existsVec k (fun w => P (vcons true w)) with
          | some w =>
              rw [h1] at h; cases h
              exact existsVec_some k (fun w => P (vcons true w)) w h1
          | none => rw [h1] at h; cases h

theorem existsVec_none : (k : Nat) → (P : Vec k → Bool) →
    existsVec k P = none → ∀ v : Vec k, P v = false
  | 0, P, h, v => by
      dsimp [existsVec] at h
      have hv : v = vzero 0 := by funext i; exact Fin.elim0 i
      rw [hv]
      cases hp : P (vzero 0) with
      | false => rfl
      | true => rw [hp] at h; cases h
  | k + 1, P, h, v => by
      dsimp [existsVec] at h
      cases h0 : existsVec k (fun w => P (vcons false w)) with
      | some w => rw [h0] at h; cases h
      | none =>
          rw [h0] at h
          cases h1 : existsVec k (fun w => P (vcons true w)) with
          | some w => rw [h1] at h; cases h
          | none =>
              let vlo : Vec k := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
              have hv_eq : v = vcons (v ⟨k, Nat.lt_succ_self k⟩) vlo := by
                funext ⟨i, hi⟩
                dsimp [vcons, vlo]
                by_cases hlt : i < k
                · rw [dite_eq_left hlt]
                · rw [dite_eq_right hlt]
                  have heq : i = k := by omega
                  subst heq; rfl
              rw [hv_eq]
              cases hb : v ⟨k, Nat.lt_succ_self k⟩ with
              | false => exact existsVec_none k (fun w => P (vcons false w)) h0 vlo
              | true => exact existsVec_none k (fun w => P (vcons true w)) h1 vlo

/-- Exact Nat count of vectors in Vec k satisfying a Boolean predicate P. -/
def countVecBool : (k : Nat) → (Vec k → Bool) → Nat
  | 0,     P => cond (P (vzero 0)) 1 0
  | k + 1, P => countVecBool k (fun v => P (vcons false v)) +
                countVecBool k (fun v => P (vcons true v))

theorem countVecBool_congr : (k : Nat) → {P Q : Vec k → Bool} →
    (∀ v, P v = Q v) → countVecBool k P = countVecBool k Q
  | 0,     _, _, h => by dsimp [countVecBool]; rw [h (vzero 0)]
  | k + 1, _, _, h => by
      dsimp [countVecBool]
      rw [countVecBool_congr k (fun v => h (vcons false v)),
          countVecBool_congr k (fun v => h (vcons true v))]

theorem countVecBool_true : (k : Nat) → countVecBool k (fun _ => true) = 2 ^ k
  | 0     => rfl
  | k + 1 => by
      dsimp [countVecBool]
      rw [countVecBool_true k]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      omega

theorem countVecBool_false : (k : Nat) → countVecBool k (fun _ => false) = 0
  | 0     => rfl
  | k + 1 => by dsimp [countVecBool]; rw [countVecBool_false k]

theorem countVecBool_xor_shift : (k : Nat) → (u : Vec k) → (P : Vec k → Bool) →
    countVecBool k (fun v => P (vxor v u)) = countVecBool k P
  | 0, u, P => by
      dsimp [countVecBool]
      have h : vxor (vzero 0) u = vzero 0 := by funext i; exact Fin.elim0 i
      rw [h]
  | k + 1, u, P => by
      let ulo : Vec k := fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hvx : ∀ (b : Bool) (v : Vec k),
          vxor (vcons b v) u = vcons (xor b (u ⟨k, Nat.lt_succ_self k⟩)) (vxor v ulo) := by
        intro b v; funext ⟨i, hi⟩
        dsimp [vxor, vcons, ulo]
        by_cases hlt : i < k
        · rw [dite_eq_left hlt, dite_eq_left hlt]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
          have heq : i = k := by omega
          subst heq; rfl
      dsimp [countVecBool]
      rw [countVecBool_congr k (fun v => congrArg P (hvx false v)),
          countVecBool_congr k (fun v => congrArg P (hvx true v))]
      cases hb : u ⟨k, Nat.lt_succ_self k⟩ with
      | false =>
          simp only [Bool.xor_false]
          rw [countVecBool_xor_shift k ulo (fun v => P (vcons false v)),
              countVecBool_xor_shift k ulo (fun v => P (vcons true v))]
      | true =>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
          rw [countVecBool_xor_shift k ulo (fun v => P (vcons true v)),
              countVecBool_xor_shift k ulo (fun v => P (vcons false v)), Nat.add_comm]

theorem countVecBool_add_not : (k : Nat) → (P : Vec k → Bool) →
    countVecBool k P + countVecBool k (fun v => !(P v)) = 2 ^ k
  | 0, P => by dsimp [countVecBool]; cases P (vzero 0) <;> rfl
  | k + 1, P => by
      dsimp [countVecBool]
      have h0 := countVecBool_add_not k (fun v => P (vcons false v))
      have h1 := countVecBool_add_not k (fun v => P (vcons true v))
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega

/-- Exact Int sum over all 2^k vectors in Vec k (used for Krawtchouk identities). -/
def sumVecInt : (k : Nat) → (Vec k → Int) → Int
  | 0,     f => f (vzero 0)
  | k + 1, f => sumVecInt k (fun v => f (vcons false v)) +
                sumVecInt k (fun v => f (vcons true v))

theorem sumVecInt_congr : (k : Nat) → {f g : Vec k → Int} →
    (∀ v, f v = g v) → sumVecInt k f = sumVecInt k g
  | 0,     _, _, h => h (vzero 0)
  | k + 1, _, _, h => by
      dsimp [sumVecInt]
      rw [sumVecInt_congr k (fun v => h (vcons false v)),
          sumVecInt_congr k (fun v => h (vcons true v))]

theorem sumVecInt_add : (k : Nat) → (f g : Vec k → Int) →
    sumVecInt k (fun v => f v + g v) = sumVecInt k f + sumVecInt k g
  | 0,     _, _ => rfl
  | k + 1, f, g => by
      dsimp [sumVecInt]
      rw [sumVecInt_add k, sumVecInt_add k]; omega

/-- Character orthogonality over F_2^k: sum_{v} (-1)^{<u, v>} = 2^k if u = 0 else 0. -/
theorem sumVecInt_char_zero : (k : Nat) →
    sumVecInt k (fun _ => (1 : Int)) = (2 ^ k : Nat)
  | 0     => rfl
  | k + 1 => by
      dsimp [sumVecInt]
      rw [sumVecInt_char_zero k]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      change ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) = ((2 ^ (k + 1) : Nat) : Int)
      rw [hpow]; omega

theorem sumVecInt_char_nonzero : (k : Nat) → (u : Vec k) → u ≠ vzero k →
    sumVecInt k (fun v => if vdot u v then (-1 : Int) else 1) = 0
  | 0, u, hne => by
      exfalso; apply hne; funext i; exact Fin.elim0 i
  | k + 1, u, hne => by
      let ulo : Vec k := fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hdot : ∀ (b : Bool) (v : Vec k),
          vdot u (vcons b v) = xor (vdot ulo v) (u ⟨k, Nat.lt_succ_self k⟩ && b) := by
        intro b v
        dsimp [vdot, vcons, ulo, xorFin]
        have hnot : ¬ (k < k) := by omega
        rw [dite_eq_right hnot]
        congr 1
        apply xorFin_congr k
        intro i; simp only [i.2, ite_true]
      dsimp [sumVecInt]
      have hleft : sumVecInt k (fun v => if vdot u (vcons false v) then (-1 : Int) else 1) =
          sumVecInt k (fun v => if vdot ulo v then (-1 : Int) else 1) :=
        sumVecInt_congr k (fun v => by rw [hdot false v, Bool.and_false, Bool.xor_false])
      have hright : sumVecInt k (fun v => if vdot u (vcons true v) then (-1 : Int) else 1) =
          sumVecInt k (fun v => if xor (vdot ulo v) (u ⟨k, Nat.lt_succ_self k⟩) then (-1 : Int) else 1) :=
        sumVecInt_congr k (fun v => by rw [hdot true v, Bool.and_true])
      rw [hleft, hright]
      cases htop : u ⟨k, Nat.lt_succ_self k⟩ with
      | true =>
          have hneg : ∀ v : Vec k,
              (if xor (vdot ulo v) true then (-1 : Int) else 1) =
              -(if vdot ulo v then (-1 : Int) else 1) := by
            intro v; cases vdot ulo v <;> rfl
          have hsum_neg : ∀ (s : Nat) (f : Vec s → Int),
              sumVecInt s (fun v => -f v) = -(sumVecInt s f) := by
            intro s
            induction s with
            | zero => intro _; rfl
            | succ s ih =>
                intro f; dsimp [sumVecInt]; rw [ih, ih]; omega
          rw [sumVecInt_congr k hneg, hsum_neg]; omega
      | false =>
          have hlo_ne : ulo ≠ vzero k := by
            intro h0; apply hne; funext ⟨i, hi⟩
            by_cases hlt : i < k
            · exact congrFun h0 ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; exact htop
          have hfalse : ∀ v : Vec k,
              (if xor (vdot ulo v) false then (-1 : Int) else 1) =
              (if vdot ulo v then (-1 : Int) else 1) := by
            intro v; rw [Bool.xor_false]
          rw [sumVecInt_congr k hfalse, sumVecInt_char_nonzero k ulo hlo_ne]; omega

/-! ### 2. Contraction Matrix & Slice-Rank Weight Lemma -/

/-- Contraction matrix T(a)_{b,c} = sum_r a_r T(r, b, c) over F_2. -/
def contractMat {n : Nat} (T : Alt3Form n) (a : Vec n) : Mat n n :=
  fun b c => xorFin n (fun r => a r && T.eval r b c)

theorem contractMat_from_parity_list {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (a : Vec n) (b c : Fin n) :
    contractMat T a b c =
      xorFin S.length (fun j => matVecMul (listToMat S) a j && listToMat S j b && listToMat S j c) := by
  dsimp [contractMat]
  have h1 : ∀ r : Fin n, (a r && T.eval r b c) =
      xorFin S.length (fun j => (listToMat S j r && a r) && (listToMat S j b && listToMat S j c)) := by
    intro r
    rw [← hrep.2 r b c, moment3_eq_xorFin_listToMat, ← xorFin_and_left]
    apply xorFin_congr S.length
    intro j
    cases a r <;> cases listToMat S j r <;> cases listToMat S j b <;> cases listToMat S j c <;> rfl
  rw [xorFin_congr n h1, xorFin_swap]
  apply xorFin_congr S.length
  intro j
  rw [xorFin_and_right, Bool.and_assoc]; rfl

/-- Collect the active indices {j : Fin t | u j = true} into a list of length vweight u. -/
def activeList : (t : Nat) → Vec t → List (Fin t)
  | 0,     _ => []
  | t + 1, u =>
      let prev := (activeList t (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).map
        (fun i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      if u ⟨t, Nat.lt_succ_self t⟩ then ⟨t, Nat.lt_succ_self t⟩ :: prev else prev

theorem activeList_length : (t : Nat) → (u : Vec t) → (activeList t u).length = vweight u
  | 0,     _ => rfl
  | t + 1, u => by
      dsimp [activeList, vweight, countFin]
      have ih := activeList_length t (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      dsimp [vweight] at ih
      cases hu : u ⟨t, Nat.lt_succ_self t⟩ with
      | false =>
          simp only [Bool.false_eq_true, ite_false, cond]
          rw [List.length_map, ih]; omega
      | true =>
          simp only [ite_true, cond]
          dsimp [List.length]; rw [List.length_map, ih]

theorem activeList_true_nat : (t : Nat) → (u : Vec t) → (idx : Nat) →
    (hidx : idx < (activeList t u).length) → u ((activeList t u)[idx]'hidx) = true
  | 0,     _, _, hidx => by dsimp [activeList] at hidx; cases hidx
  | t + 1, u, idx, hidx => by
      let ulo : Vec t := fun j => u ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      cases hu : u ⟨t, Nat.lt_succ_self t⟩ with
      | false =>
          have hdef : activeList (t + 1) u =
              (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          have hlen : idx < (activeList t ulo).length := by
            rw [hdef, List.length_map] at hidx; exact hidx
          have hget : (activeList (t + 1) u)[idx]'hidx =
              ⟨((activeList t ulo)[idx]'hlen).1, Nat.lt_succ_of_lt ((activeList t ulo)[idx]'hlen).2⟩ := by
            simp only [hdef, List.getElem_map]
          rw [hget]
          exact activeList_true_nat t ulo idx hlen
      | true =>
          have hdef : activeList (t + 1) u =
              ⟨t, Nat.lt_succ_self t⟩ :: (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          cases idx with
          | zero =>
              have hget : (activeList (t + 1) u)[0]'hidx = ⟨t, Nat.lt_succ_self t⟩ := by
                simp only [hdef, List.getElem_cons_zero]
              rw [hget]; exact hu
          | succ k =>
              have hlen : k < (activeList t ulo).length := by
                rw [hdef, List.length_cons, List.length_map] at hidx; omega
              have hget : (activeList (t + 1) u)[k + 1]'hidx =
                  ⟨((activeList t ulo)[k]'hlen).1, Nat.lt_succ_of_lt ((activeList t ulo)[k]'hlen).2⟩ := by
                simp only [hdef, List.getElem_cons_succ, List.getElem_map]
              rw [hget]
              exact activeList_true_nat t ulo k hlen

theorem activeList_true (t : Nat) (u : Vec t) (i : Fin (activeList t u).length) :
    u ((activeList t u)[i.1]) = true :=
  activeList_true_nat t u i.1 i.2

theorem xorFin_activeList : (t : Nat) → (u g : Vec t) →
    xorFin t (fun j => u j && g j) =
      xorFin (activeList t u).length (fun i => g ((activeList t u)[i.1]))
  | 0,     _, _ => rfl
  | t + 1, u, g => by
      let ulo : Vec t := fun j => u ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let glo : Vec t := fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have ih := xorFin_activeList t ulo glo
      dsimp [xorFin]
      rw [ih]
      cases hu : u ⟨t, Nat.lt_succ_self t⟩ with
      | false =>
          rw [Bool.false_and, Bool.xor_false]
          have hdef : activeList (t + 1) u =
              (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          have hlen : (activeList (t + 1) u).length = (activeList t ulo).length := by
            rw [hdef, List.length_map]
          rw [xorFin_cast hlen.symm]
          apply xorFin_congr (activeList (t + 1) u).length
          intro i
          have hi : i.1 < (activeList t ulo).length := by omega
          have hget : (activeList (t + 1) u)[i.1] =
              ⟨((activeList t ulo)[i.1]'hi).1, Nat.lt_succ_of_lt ((activeList t ulo)[i.1]'hi).2⟩ := by
            simp only [hdef, List.getElem_map]
          rw [hget]
      | true =>
          rw [Bool.true_and]
          have hdef : activeList (t + 1) u =
              ⟨t, Nat.lt_succ_self t⟩ :: (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          have hlen : (activeList (t + 1) u).length = (activeList t ulo).length + 1 := by
            rw [hdef, List.length_cons, List.length_map]
          rw [xorFin_cast hlen, xorFin_cons, Bool.xor_comm]
          congr 1
          · have h0 : (activeList (t + 1) u)[0]'(by omega) = ⟨t, Nat.lt_succ_self t⟩ := by
              simp only [hdef, List.getElem_cons_zero]
            rw [h0]
          · apply xorFin_congr (activeList t ulo).length
            intro i
            have hget : (activeList (t + 1) u)[i.1 + 1]'(by omega) =
                ⟨((activeList t ulo)[i.1]'i.2).1, Nat.lt_succ_of_lt ((activeList t ulo)[i.1]'i.2).2⟩ := by
              simp only [hdef, List.getElem_cons_succ, List.getElem_map]
            rw [hget]

theorem countFin_activeList : (t : Nat) → (u g : Vec t) →
    countFin t (fun j => u j && g j) =
      countFin (activeList t u).length (fun i => g ((activeList t u)[i.1]))
  | 0,     _, _ => rfl
  | t + 1, u, g => by
      let ulo : Vec t := fun j => u ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let glo : Vec t := fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have ih := countFin_activeList t ulo glo
      dsimp [countFin]
      rw [ih]
      have hcf_cast : ∀ {a b : Nat} (h : a = b) (f : Fin a → Bool),
          countFin a f = countFin b (fun i => f ⟨i.1, by omega⟩) := by
        intro a b h f; subst h; rfl
      have hcf_cons : ∀ {k : Nat} (f : Fin (k + 1) → Bool),
          countFin (k + 1) f = cond (f ⟨0, Nat.zero_lt_succ k⟩) 1 0 +
            countFin k (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
        intro k
        induction k with
        | zero => intro f; dsimp [countFin]; omega
        | succ k ih' =>
            intro f
            change countFin (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                   cond (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) 1 0 =
                   cond (f ⟨0, Nat.zero_lt_succ (k + 1)⟩) 1 0 +
                   (countFin k (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩) +
                    cond (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) 1 0)
            rw [ih' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
            dsimp only; omega
      cases hu : u ⟨t, Nat.lt_succ_self t⟩ with
      | false =>
          rw [Bool.false_and]; dsimp [cond]
          have hdef : activeList (t + 1) u =
              (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          have hlen : (activeList (t + 1) u).length = (activeList t ulo).length := by
            rw [hdef, List.length_map]
          rw [hcf_cast hlen.symm]
          have hcongr : countFin (activeList (t + 1) u).length
              (fun i => glo ((activeList t ulo)[i.1]'(by omega))) =
              countFin (activeList (t + 1) u).length (fun i => g ((activeList (t + 1) u)[i.1])) := by
            apply countFin_congr
            intro i
            have hi : i.1 < (activeList t ulo).length := by omega
            have hget : (activeList (t + 1) u)[i.1] =
                ⟨((activeList t ulo)[i.1]'hi).1, Nat.lt_succ_of_lt ((activeList t ulo)[i.1]'hi).2⟩ := by
              simp only [hdef, List.getElem_map]
            rw [hget]
          omega
      | true =>
          rw [Bool.true_and]
          have hdef : activeList (t + 1) u =
              ⟨t, Nat.lt_succ_self t⟩ :: (activeList t ulo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
            dsimp [activeList]; rw [hu]; rfl
          have hlen : (activeList (t + 1) u).length = (activeList t ulo).length + 1 := by
            rw [hdef, List.length_cons, List.length_map]
          rw [hcf_cast hlen, hcf_cons]
          have h0 : (activeList (t + 1) u)[0]'(by omega) = ⟨t, Nat.lt_succ_self t⟩ := by
            simp only [hdef, List.getElem_cons_zero]
          have hrest : countFin (activeList t ulo).length (fun i => glo ((activeList t ulo)[i.1])) =
              countFin (activeList t ulo).length (fun i => g ((activeList (t + 1) u)[i.1 + 1]'(by omega))) := by
            apply countFin_congr
            intro i
            have hget : (activeList (t + 1) u)[i.1 + 1]'(by omega) =
                ⟨((activeList t ulo)[i.1]'i.2).1, Nat.lt_succ_of_lt ((activeList t ulo)[i.1]'i.2).2⟩ := by
              simp only [hdef, List.getElem_cons_succ, List.getElem_map]
            rw [hget]
          dsimp only
          rw [h0, hrest]; omega

/-- Strict kernel inclusion forces strict rank drop: ker(B) < ker(A) -> rank(A) + 1 <= rank(B). -/
theorem rank_lt_of_strict_kernel_sub {m1 m2 n : Nat} (A : Mat m1 n) (B : Mat m2 n)
    (hsub : ∀ x : Vec n, matVecMul B x = vzero m2 → matVecMul A x = vzero m1)
    (a : Vec n) (hAa : matVecMul A a = vzero m1) (hBa : matVecMul B a ≠ vzero m2) :
    matRank A + 1 ≤ matRank B := by
  let kcA := rref_kernel_basis A
  let kcB := rref_kernel_basis B
  -- Form K : Mat n (kcB.free + 1) with columns = kcB.basis ++ [a].
  let K : Mat n (kcB.free + 1) := fun r j =>
    if h : j.1 < kcB.free then kcB.basis r ⟨j.1, h⟩ else a r
  -- Every column of K lies in ker(A), so K = kcA.basis * (kcA.coord * K).
  have hAK : matMulRect A K = zeroMat m1 (kcB.free + 1) := by
    funext i j
    by_cases hj : j.1 < kcB.free
    · have hcol : (fun r => K r j) = (fun r => kcB.basis r ⟨j.1, hj⟩) := by
        funext r; dsimp [K]; rw [dite_eq_left hj]
      have hBcol : matVecMul B (fun r => K r j) = vzero m2 := by
        rw [hcol]; funext i2; exact congrFun (congrFun kcB.kernel_sound i2) ⟨j.1, hj⟩
      exact congrFun (hsub _ hBcol) i
    · have hcol : (fun r => K r j) = a := by
        funext r; dsimp [K]; rw [dite_eq_right hj]
      have h1 : matMulRect A K i j = matVecMul A (fun r => K r j) i := rfl
      rw [h1, hcol]; exact congrFun hAa i
  have hK_fac : K = matMulRect kcA.basis (matMulRect kcA.coord K) := by
    funext r j
    have hAcol : matVecMul A (fun s => K s j) = vzero m1 := by
      funext i; exact congrFun (congrFun hAK i) j
    have hrec := kcA.kernel_complete (fun s => K s j) hAcol
    exact (congrFun hrec r).symm
  have hK_le : matRank K ≤ kcA.free := by
    have h1 : matRank K = matRank (matTrans K) := (matRank_trans K).symm
    have h2 : matTrans (matMulRect kcA.basis (matMulRect kcA.coord K)) =
        matMulRect (matTrans (matMulRect kcA.coord K)) (matTrans kcA.basis) := by
      funext j r; dsimp [matTrans, matMulRect]
      exact xorFin_congr kcA.free (fun s => Bool.and_comm _ _)
    rw [h1, hK_fac, h2]
    have h3 := matRank_mul_le_right (matTrans (matMulRect kcA.coord K)) (matTrans kcA.basis)
    have h4 := matRank_le_cols kcA.basis
    rw [matRank_trans] at h3
    omega
  -- Show ker(K) = {0}, so matRank K = kcB.free + 1.
  have hK_ker0 : ∀ z : Vec (kcB.free + 1), matVecMul K z = vzero n → z = vzero (kcB.free + 1) := by
    intro z hKz
    let zlo : Vec kcB.free := fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let ztop : Bool := z ⟨kcB.free, Nat.lt_succ_self kcB.free⟩
    have hKsplit : ∀ r : Fin n,
        xor (matVecMul kcB.basis zlo r) (a r && ztop) = false := by
      intro r
      have hr := congrFun hKz r
      dsimp [matVecMul, K, vzero, xorFin] at hr
      have hnot : ¬ (kcB.free < kcB.free) := by omega
      rw [dite_eq_right hnot] at hr
      have hlow : xorFin kcB.free (fun j : Fin kcB.free =>
          (if j.1 < kcB.free then kcB.basis r j else a r) && z ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
          matVecMul kcB.basis zlo r := by
        dsimp [matVecMul, zlo]
        apply xorFin_congr kcB.free; intro j; simp only [j.2, ite_true]
      rw [hlow] at hr; exact hr
    cases hzt : ztop with
    | true =>
        exfalso; apply hBa
        -- a = kcB.basis * zlo, so B * a = 0!
        have ha_eq : a = matVecMul kcB.basis zlo := by
          funext r
          have hr := hKsplit r
          rw [hzt, Bool.and_true] at hr
          cases h1 : matVecMul kcB.basis zlo r <;> cases h2 : a r <;>
            rw [h1, h2] at hr <;> first | rfl | cases hr
        rw [ha_eq, ← matMulRect_vec, kcB.kernel_sound]
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
    | false =>
        have hBzlo : matVecMul kcB.basis zlo = vzero n := by
          funext r; have hr := hKsplit r
          rw [hzt, Bool.and_false, Bool.xor_false] at hr; exact hr
        have hzlo0 : zlo = vzero kcB.free := by
          -- kcB.coord * (kcB.basis * zlo) = zlo!
          have hcb : matMulRect kcB.coord kcB.basis = idMat kcB.free := by
            funext i j; dsimp [matMulRect, idMat]
            have h1 : ∀ r : Fin n, (kcB.coord i r && kcB.basis r j) =
                (beqFin (kcB.freeCols i) r && kcB.basis r j) := by
              intro r; rw [kcB.coord_def, beqFin_comm]
            rw [xorFin_congr n h1, xorFin_delta_left, kcB.basis_free_diag]
          have h2 : matVecMul (matMulRect kcB.coord kcB.basis) zlo = vzero kcB.free := by
            rw [matMulRect_vec, hBzlo, matVecMul_zero]
          rw [hcb, matVecMul_id] at h2; exact h2
        funext ⟨j, hj⟩
        by_cases hlt : j < kcB.free
        · exact congrFun hzlo0 ⟨j, hlt⟩
        · have heq : j = kcB.free := by omega
          subst heq; exact hzt
  have hK_null0 : matNullity K = 0 := by
    cases hn : matNullity K with
    | zero => rfl
    | succ _ =>
        rcases exists_nonzero_ker K (by omega) with ⟨z, hz, hne⟩
        exact False.elim (hne (hK_ker0 z hz))
  have hrnK := (rank_nullity_rect K).1
  have hrnA := (rank_nullity_rect A).1
  have hrnB := (rank_nullity_rect B).1
  have hfa : kcA.free = matNullity A := rfl
  have hfb : kcB.free = matNullity B := rfl
  omega

/-- Slice-Rank Weight Lemma: for any pure-cubic parity list S representing T and
    any vector a with nonzero codeword Y a != 0,
      rank(contractMat T a) + 2 <= wt(Y a). -/
theorem wt_ge_rank_add_two_of_nonzero {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (a : Vec n)
    (hnz : matVecMul (listToMat S) a ≠ vzero S.length) :
    matRank (contractMat T a) + 2 ≤ vweight (matVecMul (listToMat S) a) := by
  let Y : Mat S.length n := listToMat S
  let u : Vec S.length := matVecMul Y a
  let supp := activeList S.length u
  let w : Nat := supp.length
  have hw_eq : w = vweight u := activeList_length S.length u
  -- Restricted w x n matrix Y_S on the active support of u.
  let YS : Mat w n := fun i b => Y (supp[i.1]) b
  -- Step 1: contractMat T a = YS^T * YS.
  have hgram : contractMat T a = matMulRect (matTrans YS) YS := by
    funext b c
    rw [contractMat_from_parity_list hrep a b c]
    have h1 : ∀ j : Fin S.length, (u j && Y j b && Y j c) = (u j && (Y j b && Y j c)) :=
      fun j => Bool.and_assoc _ _ _
    rw [xorFin_congr S.length h1, xorFin_activeList S.length u (fun j => Y j b && Y j c)]
    rfl
  -- Step 2: vone w is in ker(YS^T) because M_2(S) = 0.
  have hvone_ker : matVecMul (matTrans YS) (vone w) = vzero n := by
    funext b
    dsimp [matVecMul, matTrans, YS, vone, vzero]
    rw [xorFin_congr w (fun i => Bool.and_true _)]
    rw [← xorFin_activeList S.length u (fun j => Y j b)]
    -- xorFin S.length (u j && Y j b) = xorFin n (a r && moment2 S r b) = false!
    have h1 : ∀ j : Fin S.length, (u j && Y j b) =
        xorFin n (fun r => a r && (Y j r && Y j b)) := by
      intro j
      dsimp [u, matVecMul]
      rw [← xorFin_and_right]
      exact xorFin_congr n (fun r => by cases Y j r <;> cases a r <;> cases Y j b <;> rfl)
    rw [xorFin_congr S.length h1, xorFin_swap]
    have h2 : ∀ r : Fin n, xorFin S.length (fun j => a r && (Y j r && Y j b)) = false := by
      intro r
      rw [xorFin_and_left, ← moment2_eq_xorFin_listToMat S r b, hrep.1.2 r b, Bool.and_false]
    rw [xorFin_congr n h2, xorFin_false]
  -- Step 3: YS * a = vone w, and w >= 1 (since u != 0).
  have hYSa : matVecMul YS a = vone w := by
    funext i
    dsimp [matVecMul, YS, vone]
    exact activeList_true S.length u i
  have hw_pos : 0 < w := by
    cases hw : w with
    | succ _ => omega
    | zero =>
        exfalso; apply hnz; funext j
        cases huj : u j with
        | false => exact huj
        | true =>
            have hle := countFin_le S.length (fun q => beqFin q j) u (fun q hq => by
              rw [(beqFin_true_iff q j).mp hq]; exact huj)
            rw [countFin_delta] at hle
            have hw0 : countFin S.length u = 0 := by dsimp [vweight] at hw_eq; omega
            omega
  have hvone_nz : vone w ≠ vzero w := by
    intro h0
    have h := congrFun h0 ⟨0, hw_pos⟩
    cases h
  -- Step 4: matNullity (matTrans YS) >= 1, so matRank YS <= w - 1.
  have hnull_ge1 : 1 ≤ matNullity (matTrans YS) := by
    cases hn : matNullity (matTrans YS) with
    | succ _ => omega
    | zero =>
        exfalso; exact hvone_nz (kernel_trivial_of_nullity_zero (matTrans YS) hn (vone w) hvone_ker)
  have hrn_YS := (rank_nullity_rect (matTrans YS)).1
  have hrk_YS_le : matRank YS + 1 ≤ w := by
    have ht : matRank (matTrans YS) = matRank YS := matRank_trans YS
    omega
  -- Step 5: ker(YS) < ker(contractMat T a) strictly (witness a), so rank(T(a)) + 1 <= rank(YS).
  have hsub : ∀ x : Vec n, matVecMul YS x = vzero w → matVecMul (contractMat T a) x = vzero n := by
    intro x hYSx
    rw [hgram, matMulRect_vec, hYSx, matVecMul_zero]
  have hTa_a : matVecMul (contractMat T a) a = vzero n := by
    rw [hgram, matMulRect_vec, hYSa, hvone_ker]
  have hYSa_nz : matVecMul YS a ≠ vzero w := by rw [hYSa]; exact hvone_nz
  have hstrict := rank_lt_of_strict_kernel_sub (contractMat T a) YS hsub a hTa_a hYSa_nz
  change matRank (contractMat T a) + 2 ≤ vweight u
  omega

/-- Slice-Rank Weight Lemma for any non-degenerate pure-cubic form T and any a != 0. -/
theorem wt_ge_rank_add_two {n : Nat} {S : List (Vec n)} {T : Alt3Form n}
    (hrep : RepresentsPureCubic S T) (hnd : IsNonDegenerate T) {a : Vec n} (ha : a ≠ vzero n) :
    matRank (contractMat T a) + 2 ≤ vweight (matVecMul (listToMat S) a) := by
  apply wt_ge_rank_add_two_of_nonzero hrep a
  intro h0
  have hrk := nondegenerate_full_col_rank hrep hnd
  have hrn := (rank_nullity_rect (listToMat S)).1
  have hnull : matNullity (listToMat S) = 0 := by omega
  exact ha (kernel_trivial_of_nullity_zero (listToMat S) hnull a h0)

/-! ### 3. Constructive Griesmer Bound over F_2 -/

def ceilDiv2 (d : Nat) : Nat := (d + 1) / 2

def griesmerSum : Nat → Nat → Nat
  | 0,     _ => 0
  | k + 1, d => d + griesmerSum k (ceilDiv2 d)

theorem griesmerSum_zero_d : (k : Nat) → griesmerSum k 0 = 0
  | 0     => rfl
  | k + 1 => by dsimp [griesmerSum, ceilDiv2]; rw [Nat.zero_add]; exact griesmerSum_zero_d k

theorem griesmerSum_mono : (k : Nat) → {d1 d2 : Nat} → d1 ≤ d2 →
    griesmerSum k d1 ≤ griesmerSum k d2
  | 0,     _,  _,  _ => Nat.le_refl 0
  | k + 1, d1, d2, h => by
      dsimp [griesmerSum]
      have hhalf : ceilDiv2 d1 ≤ ceilDiv2 d2 := by dsimp [ceilDiv2]; omega
      have ih := griesmerSum_mono k hhalf
      omega

/-- Constructive minimum-weight nonzero codeword finder (choice-free). -/
theorem exists_min_weight_codeword {k t : Nat} (hk : 1 ≤ k) (Y : Mat t k) :
    ∃ c0 : Vec k, c0 ≠ vzero k ∧
      ∀ c : Vec k, c ≠ vzero k → vweight (matVecMul Y c0) ≤ vweight (matVecMul Y c) := by
  let hasWt : Fin (t + 1) → Bool := fun w =>
    match existsVec k (fun c => !(vbeq c (vzero k)) && Nat.beq (vweight (matVecMul Y c)) w.1) with
    | some _ => true
    | none   => false
  -- Find the minimum w in {0..t} with hasWt w = true using linear scan from 0 upward.
  have hfind_min : ∀ (m : Nat) (hm : m ≤ t + 1)
      (w_ex : Fin (t + 1)) (hw_lt : w_ex.1 < m) (hw_true : hasWt w_ex = true),
      ∃ w0 : Fin (t + 1), hasWt w0 = true ∧ ∀ w : Fin (t + 1), hasWt w = true → w0.1 ≤ w.1 := by
    intro m
    induction m with
    | zero =>
        intro _ _ hw_lt _; exact False.elim (Nat.not_lt_zero _ hw_lt)
    | succ m ih =>
        intro hm w_ex hw_lt hw_true
        cases hf : findFin m (fun i => hasWt ⟨i.1, by omega⟩) with
        | some i =>
            exact ih (by omega) ⟨i.1, by omega⟩ i.2
              (findFin_some m (fun j => hasWt ⟨j.1, by omega⟩) i hf)
        | none =>
            have hnone := findFin_none m (fun j => hasWt ⟨j.1, by omega⟩) hf
            refine ⟨⟨m, by omega⟩, ?_, ?_⟩
            · by_cases hlt : w_ex.1 < m
              · have hbad := hnone ⟨w_ex.1, hlt⟩
                have heq : (⟨w_ex.1, by omega⟩ : Fin (t + 1)) = w_ex := Fin.ext rfl
                rw [heq, hw_true] at hbad; cases hbad
              · have hv : w_ex.1 = m := by omega
                have heq : w_ex = ⟨m, by omega⟩ := Fin.ext hv
                rw [← heq]; exact hw_true
            · intro w hwt
              dsimp only
              by_cases hlt : w.1 < m
              · have hbad := hnone ⟨w.1, hlt⟩
                have heq : (⟨w.1, by omega⟩ : Fin (t + 1)) = w := Fin.ext rfl
                rw [heq, hwt] at hbad; cases hbad
              · omega
  -- Witness that some nonzero vector exists (unitVec k 0), so hasWt is true at its weight.
  let e0 : Vec k := unitVec k ⟨0, by omega⟩
  have he0_nz : e0 ≠ vzero k := by
    intro h0; have h := congrFun h0 ⟨0, by omega⟩
    dsimp [e0, unitVec, vzero] at h; rw [beqFin_self] at h; cases h
  let w_e0 := vweight (matVecMul Y e0)
  have hw_e0_le : w_e0 ≤ t := countFin_le_n t _
  have hhas_e0 : hasWt ⟨w_e0, by omega⟩ = true := by
    dsimp [hasWt]
    cases hs : existsVec k (fun c => !(vbeq c (vzero k)) && Nat.beq (vweight (matVecMul Y c)) w_e0) with
    | some _ => rfl
    | none =>
        have hno := existsVec_none k _ hs e0
        rw [(vbeq_false_iff e0 (vzero k)).mpr he0_nz] at hno
        change (!(false) && Nat.beq w_e0 w_e0) = false at hno
        rw [Nat.beq_refl] at hno; cases hno
  rcases hfind_min (t + 1) (Nat.le_refl _) ⟨w_e0, by omega⟩ (by omega) hhas_e0 with ⟨w0, hw0_true, hw0_min⟩
  dsimp [hasWt] at hw0_true
  cases hs : existsVec k (fun c => !(vbeq c (vzero k)) && Nat.beq (vweight (matVecMul Y c)) w0.1) with
  | none => rw [hs] at hw0_true; cases hw0_true
  | some c0 =>
      have hc0 := existsVec_some k _ c0 hs
      have hc0_nz : c0 ≠ vzero k := by
        cases hb : vbeq c0 (vzero k) with
        | false => exact (vbeq_false_iff _ _).mp hb
        | true => rw [hb] at hc0; cases hc0
      have hc0_wt : vweight (matVecMul Y c0) = w0.1 := by
        rw [(vbeq_false_iff c0 (vzero k)).mpr hc0_nz] at hc0
        simp only [Bool.not_false, Bool.true_and] at hc0
        exact Nat.eq_of_beq_eq_true hc0
      refine ⟨c0, hc0_nz, ?_⟩
      intro c hc_nz
      rw [hc0_wt]
      let wc := vweight (matVecMul Y c)
      have hwc_le : wc ≤ t := countFin_le_n t _
      have hhas_c : hasWt ⟨wc, by omega⟩ = true := by
        dsimp [hasWt]
        cases hsc : existsVec k (fun x => !(vbeq x (vzero k)) && Nat.beq (vweight (matVecMul Y x)) wc) with
        | some _ => rfl
        | none =>
            have hno := existsVec_none k _ hsc c
            rw [(vbeq_false_iff c (vzero k)).mpr hc_nz] at hno
            change (!(false) && Nat.beq wc wc) = false at hno
            rw [Nat.beq_refl] at hno; cases hno
      exact hw0_min ⟨wc, by omega⟩ hhas_c

/-- Exact weight sum identity: wt(v) + wt(u ^ v) = wt(u) + 2 * count(j : u_j = 0 && v_j = 1). -/
theorem vweight_add_vxor_split : {t : Nat} → (u v : Vec t) →
    vweight v + vweight (vxor u v) = vweight u + 2 * countFin t (fun j => !(u j) && v j)
  | 0,     _, _ => rfl
  | t + 1, u, v => by
      have ih := vweight_add_vxor_split
        (fun i : Fin t => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i : Fin t => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have hcongr : countFin t (vxor (fun i : Fin t => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                                     (fun i : Fin t => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
                    countFin t (fun i : Fin t => xor (u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                                                     (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := rfl
      dsimp [vweight] at ih
      rw [hcongr] at ih
      dsimp [vweight, countFin, vxor]
      cases u ⟨t, Nat.lt_succ_self t⟩ <;> cases v ⟨t, Nat.lt_succ_self t⟩ <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
                   Bool.false_xor, Bool.true_xor, cond] <;> omega

/-- Constructive Griesmer Bound over F_2 for ALL binary linear [t, k, >= d] codes:
    griesmerSum k d <= t. -/
theorem griesmer_bound_f2 : (k : Nat) → {t d : Nat} → (Y : Mat t k) →
    (∀ c : Vec k, c ≠ vzero k → d ≤ vweight (matVecMul Y c)) →
    griesmerSum k d ≤ t
  | 0, _, _, _, _ => Nat.zero_le _
  | k + 1, t, d, Y, hmin => by
      by_cases hd0 : d = 0
      · subst hd0; rw [griesmerSum_zero_d]; exact Nat.zero_le t
      · rcases exists_min_weight_codeword (by omega) Y with ⟨c0, hc0_nz, hc0_min⟩
        let u : Vec t := matVecMul Y c0
        let w0 : Nat := vweight u
        have hw0_ge_d : d ≤ w0 := hmin c0 hc0_nz
        have hw0_le_t : w0 ≤ t := countFin_le_n t u
        -- Find a coordinate p0 : Fin (k + 1) where c0 p0 = true.
        cases hfp : findFin (k + 1) c0 with
        | none =>
            exfalso; apply hc0_nz; funext i; exact findFin_none (k + 1) c0 hfp i
        | some p0 =>
            have hp0 : c0 p0 = true := findFin_some (k + 1) c0 p0 hfp
            -- Residual coordinates: where u j = false.
            let notu : Vec t := fun j => !(u j)
            let zeros := activeList t notu
            let r : Nat := zeros.length
            have hr_eq : r + w0 = t := by
              have hl := activeList_length t notu
              dsimp [vweight] at hl
              have hcomp : ∀ (s : Nat) (f : Fin s → Bool),
                  countFin s (fun i => !(f i)) + countFin s f = s := by
                intro s; induction s with
                | zero => intro _; rfl
                | succ s ih =>
                    intro f; dsimp [countFin]
                    have h := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                    cases f ⟨s, Nat.lt_succ_self s⟩ <;>
                      simp only [Bool.not_false, Bool.not_true, cond] <;> omega
              have hsum := hcomp t u
              change countFin t notu + w0 = t at hsum
              change zeros.length = countFin t notu at hl
              omega
            -- Residual generator matrix Y_res : Mat r k using columns skipFin p0 j.
            let Y_res : Mat r k := fun i j => Y (zeros[i.1]) (skipFin p0 j)
            -- Lift any c' : Vec k to Vec (k + 1) with 0 at p0.
            let lift : Vec k → Vec (k + 1) := fun c' a =>
              match findFin k (fun j => beqFin (skipFin p0 j) a) with
              | some j => c' j
              | none   => false
            have hlift_p0 : ∀ c' : Vec k, lift c' p0 = false := by
              intro c'; dsimp [lift]
              cases hf : findFin k (fun j => beqFin (skipFin p0 j) p0) with
              | none => rfl
              | some j =>
                  have hs := (beqFin_true_iff _ _).mp
                    (findFin_some k (fun j => beqFin (skipFin p0 j) p0) j hf)
                  exact False.elim (skipFin_ne p0 j hs)
            have hlift_skip : ∀ (c' : Vec k) (j : Fin k), lift c' (skipFin p0 j) = c' j := by
              intro c' j; dsimp [lift]
              cases hf : findFin k (fun j' => beqFin (skipFin p0 j') (skipFin p0 j)) with
              | some j' =>
                  have hs := (beqFin_true_iff _ _).mp
                    (findFin_some k (fun j' => beqFin (skipFin p0 j') (skipFin p0 j)) j' hf)
                  rw [skipFin_inj p0 hs]
              | none =>
                  have hno := findFin_none k _ hf j
                  rw [beqFin_self] at hno; cases hno
            have hlift_mul : ∀ (c' : Vec k) (i : Fin r),
                matVecMul Y_res c' i = matVecMul Y (lift c') (zeros[i.1]) := by
              intro c' i
              dsimp [matVecMul, Y_res]
              rw [xorFin_skip k p0, hlift_p0 c', Bool.and_false, Bool.false_xor]
              apply xorFin_congr k
              intro j; rw [hlift_skip c' j]
            -- Prove residual minimum distance >= ceilDiv2 d.
            have hres_min : ∀ c' : Vec k, c' ≠ vzero k →
                ceilDiv2 d ≤ vweight (matVecMul Y_res c') := by
              intro c' hc'_nz
              let c1 : Vec (k + 1) := lift c'
              let c2 : Vec (k + 1) := vxor c0 c1
              have hc1_nz : c1 ≠ vzero (k + 1) := by
                intro h0; apply hc'_nz; funext j
                have hj := congrFun h0 (skipFin p0 j)
                dsimp [c1, vzero] at hj
                rw [hlift_skip c' j] at hj; exact hj
              have hc2_nz : c2 ≠ vzero (k + 1) := by
                intro h0
                have h := congrFun h0 p0
                dsimp [c2, c1, vxor, vzero] at h
                rw [hp0, hlift_p0 c'] at h; cases h
              have hw1 : w0 ≤ vweight (matVecMul Y c1) := hc0_min c1 hc1_nz
              have hw2 : w0 ≤ vweight (matVecMul Y c2) := hc0_min c2 hc2_nz
              have hYc2 : matVecMul Y c2 = vxor u (matVecMul Y c1) := matVecMul_vxor Y c0 c1
              have hsplit := vweight_add_vxor_split u (matVecMul Y c1)
              rw [← hYc2] at hsplit
              have hcnt : countFin t (fun j => !(u j) && matVecMul Y c1 j) =
                  vweight (matVecMul Y_res c') := by
                rw [countFin_activeList t notu (matVecMul Y c1)]
                dsimp [vweight]
                apply countFin_congr r
                intro i; exact (hlift_mul c' i).symm
              rw [hcnt] at hsplit
              dsimp [ceilDiv2]
              omega
            have ih := griesmer_bound_f2 k Y_res hres_min
            dsimp [griesmerSum]
            omega

/-! ### 4. Theorem 4: Closed-Form Omega(n) Strict-Defect Theorem & Division-Algebra Family C^(k) -/

/-- Exact integer ceil(log_2(m)): smallest r <= m with m <= 2^r. -/
def ceilLog2Aux : Nat → Nat → Nat → Nat
  | 0,     _, r => r
  | fuel + 1, m, r => if m ≤ 2 ^ r then r else ceilLog2Aux fuel m (r + 1)

def ceilLog2 (m : Nat) : Nat := ceilLog2Aux m m 0

theorem ceilLog2Aux_pow : (fuel m r : Nat) → m ≤ 2 ^ (r + fuel) →
    m ≤ 2 ^ (ceilLog2Aux fuel m r)
  | 0, m, r, h => h
  | fuel + 1, m, r, h => by
      dsimp [ceilLog2Aux]
      by_cases hle : m ≤ 2 ^ r
      · simp only [hle, ite_true]
      · simp only [hle, ite_false]
        apply ceilLog2Aux_pow fuel m (r + 1)
        have heq : r + 1 + fuel = r + (fuel + 1) := by omega
        rw [heq]; exact h

theorem nat_le_two_pow : (m : Nat) → m ≤ 2 ^ m
  | 0     => Nat.zero_le _
  | m + 1 => by
      have ih := nat_le_two_pow m
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

theorem ceilLog2_pow (m : Nat) : m ≤ 2 ^ (ceilLog2 m) := by
  dsimp [ceilLog2]
  apply ceilLog2Aux_pow m m 0
  have h : 0 + m = m := by omega
  rw [h]; exact nat_le_two_pow m

theorem ceilLog2Aux_le : (fuel m r b : Nat) → r ≤ b → m ≤ 2 ^ b →
    ceilLog2Aux fuel m r ≤ b
  | 0, _, _, _, hrb, _ => hrb
  | fuel + 1, m, r, b, hrb, hmb => by
      dsimp [ceilLog2Aux]
      by_cases hle : m ≤ 2 ^ r
      · simp only [hle, ite_true]; exact hrb
      · simp only [hle, ite_false]
        have hlt : r < b := by
          by_cases heq : r = b
          · subst heq; exact False.elim (hle hmb)
          · omega
        exact ceilLog2Aux_le fuel m (r + 1) b (by omega) hmb

theorem ceilLog2_le_of_pow {m b : Nat} (h : m ≤ 2 ^ b) : ceilLog2 m ≤ b :=
  ceilLog2Aux_le m m 0 b (Nat.zero_le b) h

theorem ceilLog2_pos {m : Nat} (hm : 2 ≤ m) : 1 ≤ ceilLog2 m := by
  have hp := ceilLog2_pow m
  cases hr : ceilLog2 m with
  | zero => rw [hr] at hp; dsimp [Nat.pow] at hp; omega
  | succ _ => omega

theorem griesmerSum_ge_two_mul_sub_two : (r : Nat) → 1 ≤ r → (m : Nat) → 1 ≤ m → m ≤ 2 ^ r →
    2 * m - 2 ≤ griesmerSum r m
  | 0,     hr, _, _,  _ => by omega
  | 1,     _,  m, _, hm => by dsimp [griesmerSum, Nat.pow] at hm ⊢; omega
  | r + 2, _,  m, hm1, hm2 => by
      change 2 * m - 2 ≤ m + griesmerSum (r + 1) (ceilDiv2 m)
      have hhalf1 : 1 ≤ ceilDiv2 m := by dsimp [ceilDiv2]; omega
      have hhalf2 : ceilDiv2 m ≤ 2 ^ (r + 1) := by
        dsimp [ceilDiv2]
        have hp : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have ih := griesmerSum_ge_two_mul_sub_two (r + 1) (by omega) (ceilDiv2 m) hhalf1 hhalf2
      dsimp [ceilDiv2] at ih ⊢
      omega

theorem griesmerSum_ge_len : (s m : Nat) → 1 ≤ m → s ≤ griesmerSum s m
  | 0,     _, _  => Nat.zero_le _
  | s + 1, m, hm => by
      dsimp [griesmerSum]
      have hhalf : 1 ≤ ceilDiv2 m := by dsimp [ceilDiv2]; omega
      have ih := griesmerSum_ge_len s (ceilDiv2 m) hhalf
      omega

theorem griesmerSum_split : (a b m : Nat) → 1 ≤ m →
    griesmerSum a m + b ≤ griesmerSum (a + b) m
  | 0,     b, m, hm => by
      have h0 : 0 + b = b := by omega
      rw [h0]; dsimp [griesmerSum]; rw [Nat.zero_add]; exact griesmerSum_ge_len b m hm
  | a + 1, b, m, hm => by
      have h1 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1]; dsimp [griesmerSum]
      have hhalf : 1 ≤ ceilDiv2 m := by dsimp [ceilDiv2]; omega
      have ih := griesmerSum_split a b (ceilDiv2 m) hhalf
      omega

theorem two_k_add_2_le_pow_k_add_1 : (k : Nat) → 1 ≤ k → 2 * k + 2 ≤ 2 ^ (k + 1)
  | 0,     hk => by omega
  | 1,     _  => by decide
  | k + 2, _  => by
      have ih : 2 * (k + 1) + 2 ≤ 2 ^ (k + 2) := two_k_add_2_le_pow_k_add_1 (k + 1) (by omega)
      change 2 * (k + 2) + 2 ≤ 2 ^ ((k + 2) + 1)
      rw [Nat.pow_succ]
      omega

/-- Theorem 4 (Closed-Form Omega(n) Strict-Defect Lower Bound):
    For any k >= 1 and any pure-cubic form T on n = 3k qubits whose contraction
    rank is at least 2k on every nonzero vector, EVERY odd-length parity list S
    representing T satisfies
      |S| >= griesmerSum (3k) (2k + 2)
      |S| >= (6k + 1) + 2 * ceil((k + 1 - ceilLog2(2k + 2)) / 2)
      |S| >= (6k + 1) + (k + 1 - ceilLog2(2k + 2)). -/
theorem uniform_rank_2k_defect {k : Nat} (hk : 1 ≤ k) (T : Alt3Form (3 * k))
    (hrk : ∀ a : Vec (3 * k), a ≠ vzero (3 * k) → 2 * k ≤ matRank (contractMat T a))
    (S : List (Vec (3 * k))) (hrep : RepresentsPureCubic S T) (hodd : S.length % 2 = 1) :
    griesmerSum (3 * k) (2 * k + 2) ≤ S.length ∧
    6 * k + 1 + 2 * ((k + 1 - ceilLog2 (2 * k + 2) + 1) / 2) ≤ S.length ∧
    6 * k + 1 + (k + 1 - ceilLog2 (2 * k + 2)) ≤ S.length := by
  -- Non-degeneracy follows immediately from contraction rank >= 2k >= 2 > 0!
  have hnd : IsNonDegenerate T := by
    intro a ha
    have hr := hrk a ha
    have hpos : 0 < matRank (contractMat T a) := by omega
    -- If contractMat T a = 0 then matRank = 0, contradiction.
    cases hf : findFin (3 * k) (fun b =>
        match findFin (3 * k) (fun c => contractMat T a b c) with
        | some _ => true
        | none   => false) with
    | none =>
        exfalso
        have hzero : contractMat T a = zeroMat (3 * k) (3 * k) := by
          funext b c
          have hno := findFin_none (3 * k) _ hf b
          cases hf2 : findFin (3 * k) (fun c' => contractMat T a b c') with
          | some _ => rw [hf2] at hno; cases hno
          | none => exact findFin_none (3 * k) _ hf2 c
        have hnull : matNullity (contractMat T a) = 3 * k := by
          have hrn := (rank_nullity_rect (contractMat T a)).1
          have hker_all : ∀ x : Vec (3 * k), matVecMul (contractMat T a) x = vzero (3 * k) := by
            intro x; funext b; rw [hzero]; dsimp [matVecMul, zeroMat, vzero]
            rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
          have hle := rank_le_of_kernel_sub (contractMat T a) (zeroMat (3 * k) (3 * k))
            (fun x _ => hker_all x)
          -- zeroMat has rank 0:
          have hrk0 : matRank (zeroMat (3 * k) (3 * k)) = 0 := by
            let kc := rref_kernel_basis (zeroMat (3 * k) (3 * k))
            have hle' := rank_le_of_kernel_sub (zeroMat (3 * k) (3 * k)) (zeroMat 0 (3 * k))
              (fun x _ => by
                funext b; dsimp [matVecMul, zeroMat, vzero]
                rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false])
            have h0 := matRank_le_rows (zeroMat 0 (3 * k))
            omega
          omega
        have hrn := (rank_nullity_rect (contractMat T a)).1
        omega
    | some b =>
        have hsb := findFin_some (3 * k) _ b hf
        cases hf2 : findFin (3 * k) (fun c => contractMat T a b c) with
        | none => rw [hf2] at hsb; cases hsb
        | some c =>
            have hsc := findFin_some (3 * k) _ c hf2
            refine ⟨unitVec (3 * k) b, unitVec (3 * k) c, ?_⟩
            dsimp [Alt3Form.evalLin]
            have hinner : ∀ x : Fin (3 * k),
                xorFin (3 * k) (fun y => xorFin (3 * k) (fun z =>
                  a x && unitVec (3 * k) b y && unitVec (3 * k) c z && T.eval x y z)) =
                (a x && T.eval x b c) := by
              intro x
              have hz : ∀ y : Fin (3 * k),
                  xorFin (3 * k) (fun z => a x && unitVec (3 * k) b y && unitVec (3 * k) c z && T.eval x y z) =
                  (beqFin b y && (a x && T.eval x y c)) := by
                intro y
                have h1 : ∀ z : Fin (3 * k),
                    (a x && unitVec (3 * k) b y && unitVec (3 * k) c z && T.eval x y z) =
                    (beqFin c z && (beqFin b y && (a x && T.eval x y z))) := by
                  intro z; dsimp [unitVec]; rw [beqFin_comm z c, beqFin_comm y b]
                  cases a x <;> cases beqFin b y <;> cases beqFin c z <;> cases T.eval x y z <;> rfl
                rw [xorFin_congr (3 * k) h1, xorFin_delta_left]
              rw [xorFin_congr (3 * k) hz, xorFin_delta_left]
            rw [xorFin_congr (3 * k) hinner]
            exact hsc
  -- Apply Slice-Rank Weight Lemma + Constructive Griesmer Bound.
  have hwt_min : ∀ a : Vec (3 * k), a ≠ vzero (3 * k) →
      2 * k + 2 ≤ vweight (matVecMul (listToMat S) a) := by
    intro a ha
    have h1 := wt_ge_rank_add_two hrep hnd ha
    have h2 := hrk a ha
    omega
  have hgries : griesmerSum (3 * k) (2 * k + 2) ≤ S.length :=
    griesmer_bound_f2 (3 * k) (listToMat S) hwt_min
  -- Closed-form lower bound on griesmerSum (3k) (2k + 2):
  let r := ceilLog2 (2 * k + 2)
  have hr_pos : 1 ≤ r := ceilLog2_pos (by omega)
  have hr_pow : 2 * k + 2 ≤ 2 ^ r := ceilLog2_pow (2 * k + 2)
  have hr_le : r ≤ k + 1 := ceilLog2_le_of_pow (two_k_add_2_le_pow_k_add_1 k hk)
  have hhead : 4 * k + 2 ≤ griesmerSum r (2 * k + 2) := by
    have h := griesmerSum_ge_two_mul_sub_two r hr_pos (2 * k + 2) (by omega) hr_pow
    omega
  have hsplit := griesmerSum_split r (3 * k - r) (2 * k + 2) (by omega)
  have hsum_eq : r + (3 * k - r) = 3 * k := by omega
  rw [hsum_eq] at hsplit
  have hr_le' : ceilLog2 (2 * k + 2) ≤ k + 1 := hr_le
  have hadd : 7 * k + 2 ≤ S.length + ceilLog2 (2 * k + 2) := by
    change 4 * k + 2 ≤ griesmerSum (ceilLog2 (2 * k + 2)) (2 * k + 2) at hhead
    change griesmerSum (ceilLog2 (2 * k + 2)) (2 * k + 2) + (3 * k - ceilLog2 (2 * k + 2)) ≤
      griesmerSum (3 * k) (2 * k + 2) at hsplit
    omega
  refine ⟨hgries, ?_, ?_⟩
  · omega
  · omega

/-! ### 4b. Exact Binary Digit-Sum Griesmer Identity (S4.1): g(k) = 7k + 1 - s_2(k) -/

/-- Exact binary population count s_2(n) (structural recursion via fuel). -/
def popCountAux : Nat → Nat → Nat
  | 0,        _ => 0
  | fuel + 1, n => if n == 0 then 0 else (n % 2) + popCountAux fuel (n / 2)

def popCountNat (n : Nat) : Nat := popCountAux n n

theorem popCountAux_extra_fuel : (fuel : Nat) → (n : Nat) → n ≤ fuel →
    popCountAux (fuel + 1) n = popCountAux fuel n
  | 0, n, hn => by
      have h0 : n = 0 := by omega
      subst h0; rfl
  | fuel + 1, n, hn => by
      cases n with
      | zero => rfl
      | succ m =>
          change ((m + 1) % 2) + popCountAux (fuel + 1) ((m + 1) / 2) =
                 ((m + 1) % 2) + popCountAux fuel ((m + 1) / 2)
          have hle : (m + 1) / 2 ≤ fuel := by omega
          rw [popCountAux_extra_fuel fuel ((m + 1) / 2) hle]

theorem popCountAux_ge : (fuel n : Nat) → n ≤ fuel → popCountAux fuel n = popCountNat n := by
  intro fuel
  induction fuel with
  | zero =>
      intro n hn; have h0 : n = 0 := by omega
      subst h0; rfl
  | succ f ih =>
      intro n hn
      by_cases hle : n ≤ f
      · rw [popCountAux_extra_fuel f n hle, ih n hle]
      · have heq : n = f + 1 := by omega
        subst heq; rfl

theorem popCountNat_zero : popCountNat 0 = 0 := rfl

theorem popCountNat_succ (n : Nat) :
    popCountNat (n + 1) = (n + 1) % 2 + popCountNat ((n + 1) / 2) := by
  dsimp [popCountNat]
  change ((n + 1) % 2) + popCountAux n ((n + 1) / 2) =
         ((n + 1) % 2) + popCountNat ((n + 1) / 2)
  rw [popCountAux_ge n ((n + 1) / 2) (by omega)]

theorem popCountNat_two_mul_add_one (k : Nat) :
    popCountNat (2 * k + 1) = 1 + popCountNat k := by
  rw [popCountNat_succ (2 * k)]
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  rw [hm, hd]

theorem popCountNat_le : (n : Nat) → popCountNat n ≤ n := by
  have haux : ∀ (fuel n : Nat), popCountAux fuel n ≤ n := by
    intro fuel
    induction fuel with
    | zero => intro _; exact Nat.zero_le _
    | succ f ih =>
        intro n
        cases n with
        | zero => exact Nat.zero_le _
        | succ m =>
            change ((m + 1) % 2) + popCountAux f ((m + 1) / 2) ≤ m + 1
            have h := ih ((m + 1) / 2)
            omega
  intro n; exact haux n n

def floorDiv2Sum : Nat → Nat → Nat
  | 0,     _ => 0
  | r + 1, m => m + floorDiv2Sum r (m / 2)

theorem floorDiv2Sum_zero : (r : Nat) → floorDiv2Sum r 0 = 0
  | 0     => rfl
  | r + 1 => by dsimp [floorDiv2Sum]; rw [Nat.zero_add]; exact floorDiv2Sum_zero r

theorem griesmerSum_succ_eq_floorDiv2Sum : (r m : Nat) →
    griesmerSum r (m + 1) = r + floorDiv2Sum r m
  | 0,     _ => rfl
  | r + 1, m => by
      dsimp [griesmerSum, floorDiv2Sum, ceilDiv2]
      have hdiv : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [hdiv, griesmerSum_succ_eq_floorDiv2Sum r (m / 2)]
      omega

theorem floorDiv2Sum_exact_popCount : (r m : Nat) → m < 2 ^ r →
    floorDiv2Sum r m + popCountNat m = 2 * m
  | 0, m, hm => by
      dsimp [Nat.pow] at hm
      have h0 : m = 0 := by omega
      subst h0; rfl
  | r + 1, m, hm => by
      cases m with
      | zero => rw [floorDiv2Sum_zero, popCountNat_zero]
      | succ k =>
          dsimp [floorDiv2Sum]
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
          have hhalf : (k + 1) / 2 < 2 ^ r := by omega
          have ih := floorDiv2Sum_exact_popCount r ((k + 1) / 2) hhalf
          rw [popCountNat_succ k]
          omega

theorem two_k_add_1_lt_pow_3k : (k : Nat) → 1 ≤ k → 2 * k + 1 < 2 ^ (3 * k)
  | 0,     hk => by omega
  | 1,     _  => by decide
  | k + 2, _  => by
      have ih : 2 * (k + 1) + 1 < 2 ^ (3 * (k + 1)) := two_k_add_1_lt_pow_3k (k + 1) (by omega)
      have hpow : 2 ^ (3 * (k + 2)) = 2 ^ (3 * (k + 1)) * 8 := by
        have heq : 3 * (k + 2) = 3 * (k + 1) + 3 := by omega
        rw [heq, Nat.pow_add]
      omega

/-- Exact Griesmer closed form (S4.1):
    griesmerSum (3k) (2k + 2) = 7k + 1 - s_2(k) for ALL k >= 1. -/
theorem griesmerSum_exact_popCount {k : Nat} (hk : 1 ≤ k) :
    griesmerSum (3 * k) (2 * k + 2) = 7 * k + 1 - popCountNat k := by
  have h1 := griesmerSum_succ_eq_floorDiv2Sum (3 * k) (2 * k + 1)
  change griesmerSum (3 * k) (2 * k + 2) = 3 * k + floorDiv2Sum (3 * k) (2 * k + 1) at h1
  have h2 := floorDiv2Sum_exact_popCount (3 * k) (2 * k + 1) (two_k_add_1_lt_pow_3k k hk)
  have h3 := popCountNat_two_mul_add_one k
  have h4 := popCountNat_le k
  omega

/-- Exact odd-rounded digit-sum defect lower bound (S4.1):
    For any pure-cubic form T on 3k qubits with uniform contraction rank >= 2k,
    every odd parity list S satisfies
      |S| >= 7k + 1 - s_2(k)  and  |S| >= (6k + 1) + 2 * ceil((k - s_2(k)) / 2). -/
theorem uniform_rank_2k_defect_exact {k : Nat} (hk : 1 ≤ k) (T : Alt3Form (3 * k))
    (hrk : ∀ a : Vec (3 * k), a ≠ vzero (3 * k) → 2 * k ≤ matRank (contractMat T a))
    (S : List (Vec (3 * k))) (hrep : RepresentsPureCubic S T) (hodd : S.length % 2 = 1) :
    7 * k + 1 - popCountNat k ≤ S.length ∧
    6 * k + 1 + 2 * ((k - popCountNat k + 1) / 2) ≤ S.length := by
  have hbase := (uniform_rank_2k_defect hk T hrk S hrep hodd).1
  rw [griesmerSum_exact_popCount hk] at hbase
  have hle := popCountNat_le k
  exact ⟨hbase, by omega⟩

/-- Abstract F_2-division algebra of dimension k (realized by every finite field F_{2^k}):
    bilinear multiplication with no zero divisors + non-degenerate linear trace. -/
structure DivisionAlg (k : Nat) where
  mul : Vec k → Vec k → Vec k
  tr  : Vec k → Bool
  mul_zero_left : ∀ y, mul (vzero k) y = vzero k
  mul_xor_left  : ∀ x1 x2 y, mul (vxor x1 x2) y = vxor (mul x1 y) (mul x2 y)
  mul_xor_right : ∀ x y1 y2, mul x (vxor y1 y2) = vxor (mul x y1) (mul x y2)
  mul_comm      : ∀ x y, mul x y = mul y x
  mul_assoc     : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  no_zero_div   : ∀ x y, x ≠ vzero k → y ≠ vzero k → mul x y ≠ vzero k
  tr_xor        : ∀ x y, tr (vxor x y) = xor (tr x) (tr y)
  tr_nondeg     : ∀ x, x ≠ vzero k → ∃ y, tr (mul x y) = true

/-- Helper: extract block 0, 1, or 2 from a vector in Vec (3 * k). -/
def block0 {k : Nat} (a : Vec (3 * k)) : Vec k := fun i => a ⟨i.1, by omega⟩
def block1 {k : Nat} (a : Vec (3 * k)) : Vec k := fun i => a ⟨k + i.1, by omega⟩
def block2 {k : Nat} (a : Vec (3 * k)) : Vec k := fun i => a ⟨2 * k + i.1, by omega⟩

/-- The field-trace alternating 3-form C^(k)(X, Y, Z) = Tr(XYZ) on 3k qubits. -/
def fieldTraceEval {k : Nat} (D : DivisionAlg k) (a b c : Fin (3 * k)) : Bool :=
  let u := unitVec (3 * k) a
  let v := unitVec (3 * k) b
  let w := unitVec (3 * k) c
  let t (x y z : Vec (3 * k)) : Bool :=
    D.tr (D.mul (block0 x) (D.mul (block1 y) (block2 z)))
  xor (xor (t u v w) (t u w v))
      (xor (xor (t v u w) (t v w u))
           (xor (t w u v) (t w v u)))

def fieldTraceCubic {k : Nat} (D : DivisionAlg k) : Alt3Form (3 * k) where
  eval := fieldTraceEval D
  sym12 := by
    intro a b c; dsimp [fieldTraceEval]
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) b)) (block2 (unitVec (3 * k) c)))) = t1
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) c)) (block2 (unitVec (3 * k) b)))) = t2
    generalize D.tr (D.mul (block0 (unitVec (3 * k) b)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) c)))) = t3
    generalize D.tr (D.mul (block0 (unitVec (3 * k) b)) (D.mul (block1 (unitVec (3 * k) c)) (block2 (unitVec (3 * k) a)))) = t4
    generalize D.tr (D.mul (block0 (unitVec (3 * k) c)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) b)))) = t5
    generalize D.tr (D.mul (block0 (unitVec (3 * k) c)) (D.mul (block1 (unitVec (3 * k) b)) (block2 (unitVec (3 * k) a)))) = t6
    cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl
  sym23 := by
    intro a b c; dsimp [fieldTraceEval]
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) b)) (block2 (unitVec (3 * k) c)))) = t1
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) c)) (block2 (unitVec (3 * k) b)))) = t2
    generalize D.tr (D.mul (block0 (unitVec (3 * k) b)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) c)))) = t3
    generalize D.tr (D.mul (block0 (unitVec (3 * k) b)) (D.mul (block1 (unitVec (3 * k) c)) (block2 (unitVec (3 * k) a)))) = t4
    generalize D.tr (D.mul (block0 (unitVec (3 * k) c)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) b)))) = t5
    generalize D.tr (D.mul (block0 (unitVec (3 * k) c)) (D.mul (block1 (unitVec (3 * k) b)) (block2 (unitVec (3 * k) a)))) = t6
    cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl
  alt12 := by
    intro a c; dsimp [fieldTraceEval]
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) c)))) = t1
    generalize D.tr (D.mul (block0 (unitVec (3 * k) a)) (D.mul (block1 (unitVec (3 * k) c)) (block2 (unitVec (3 * k) a)))) = t2
    generalize D.tr (D.mul (block0 (unitVec (3 * k) c)) (D.mul (block1 (unitVec (3 * k) a)) (block2 (unitVec (3 * k) a)))) = t3
    cases t1 <;> cases t2 <;> cases t3 <;> rfl

/-- Explicit GF(4) = F_2[w]/(w^2 + w + 1) division algebra (k = 2, n = 6, O_6.3). -/
def gf4Alg : DivisionAlg 2 where
  mul := fun x y => fun i =>
    let x0 := x 0; let x1 := x 1
    let y0 := y 0; let y1 := y 1
    match i with
    | ⟨0, _⟩ => xor (x0 && y0) (x1 && y1)
    | ⟨1, _⟩ => xor (xor (x0 && y1) (x1 && y0)) (x1 && y1)
  tr := fun x => x 1
  mul_zero_left := by
    intro y; funext i; cases i with | mk iv hi =>
    cases iv with
    | zero => rfl
    | succ iv' => cases iv' with | zero => rfl | succ _ => omega
  mul_xor_left := by
    intro x1 x2 y; funext ⟨iv, hi⟩
    cases iv with
    | zero =>
        dsimp [vxor]
        cases x1 0 <;> cases x2 0 <;> cases x1 1 <;> cases x2 1 <;> cases y 0 <;> cases y 1 <;> rfl
    | succ iv' =>
        cases iv' with
        | zero =>
            dsimp [vxor]
            cases x1 0 <;> cases x2 0 <;> cases x1 1 <;> cases x2 1 <;> cases y 0 <;> cases y 1 <;> rfl
        | succ _ => omega
  mul_xor_right := by
    intro x y1 y2; funext ⟨iv, hi⟩
    cases iv with
    | zero =>
        dsimp [vxor]
        cases x 0 <;> cases x 1 <;> cases y1 0 <;> cases y2 0 <;> cases y1 1 <;> cases y2 1 <;> rfl
    | succ iv' =>
        cases iv' with
        | zero =>
            dsimp [vxor]
            cases x 0 <;> cases x 1 <;> cases y1 0 <;> cases y2 0 <;> cases y1 1 <;> cases y2 1 <;> rfl
        | succ _ => omega
  mul_comm := by
    intro x y; funext ⟨iv, hi⟩
    cases iv with
    | zero => cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> rfl
    | succ iv' =>
        cases iv' with
        | zero => cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> rfl
        | succ _ => omega
  mul_assoc := by
    intro x y z; funext ⟨iv, hi⟩
    cases iv with
    | zero =>
        cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> cases z 0 <;> cases z 1 <;> rfl
    | succ iv' =>
        cases iv' with
        | zero =>
            cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> cases z 0 <;> cases z 1 <;> rfl
        | succ _ => omega
  no_zero_div := by
    intro x y hx hy hmul
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    dsimp [vzero] at h0 h1
    have h2vec : ∀ (v : Vec 2), v 0 = false → v 1 = false → v = vzero 2 := by
      intro v hv0 hv1; funext ⟨i, hi⟩
      cases i with
      | zero => exact hv0
      | succ i' => cases i' with | zero => exact hv1 | succ _ => omega
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp only [hx0, hx1, hy0, hy1] at h0 h1 <;>
      first
        | exact hx (h2vec x hx0 hx1)
        | exact hy (h2vec y hy0 hy1)
        | exact absurd h0 (by decide)
        | exact absurd h1 (by decide)
  tr_xor := fun _ _ => rfl
  tr_nondeg := by
    intro x hx
    have h2vec : ∀ (v : Vec 2), v 0 = false → v 1 = false → v = vzero 2 := by
      intro v hv0 hv1; funext ⟨i, hi⟩
      cases i with
      | zero => exact hv0
      | succ i' => cases i' with | zero => exact hv1 | succ _ => omega
    cases hx0 : x 0 <;> cases hx1 : x 1
    · exact False.elim (hx (h2vec x hx0 hx1))
    · refine ⟨unitVec 2 0, ?_⟩; dsimp [unitVec]; rfl
    · refine ⟨unitVec 2 1, ?_⟩; dsimp [unitVec]; rfl
    · refine ⟨unitVec 2 0, ?_⟩; dsimp [unitVec]; rfl

/-! ### 4c. Contraction-Rank Proof for General DivisionAlg k (A2-5) & End-to-End Theorem 4 -/

/-- Any linear functional f : Vec n -> Bool expands over unit basis vectors. -/
theorem linear_vec_expand {n : Nat} (f : Vec n → Bool)
    (h0 : f (vzero n) = false) (hx : ∀ u v, f (vxor u v) = xor (f u) (f v)) (u : Vec n) :
    f u = xorFin n (fun r => u r && f (unitVec n r)) := by
  have hrec : ∀ (m : Nat) (hm : m ≤ n) (w : Vec n),
      (∀ i : Fin n, m ≤ i.1 → w i = false) →
      f w = xorFin m (fun r => w ⟨r.1, by omega⟩ && f (unitVec n ⟨r.1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
        intro _ w hw
        have hw0 : w = vzero n := by
          funext i; exact hw i (Nat.zero_le _)
        rw [hw0, h0]; rfl
    | succ m ih =>
        intro hm w hw
        let idx : Fin n := ⟨m, by omega⟩
        let wlo : Vec n := fun i => if Nat.beq i.1 m then false else w i
        have hwlo_zero : ∀ i : Fin n, m ≤ i.1 → wlo i = false := by
          intro i hi
          dsimp [wlo]
          by_cases hmeq : i.1 = m
          · rw [hmeq, Nat.beq_refl]; rfl
          · have hgt : m + 1 ≤ i.1 := by omega
            cases hb : Nat.beq i.1 m
            · exact hw i hgt
            · rfl
        have hw_split : w = vxor wlo (if w idx then unitVec n idx else vzero n) := by
          funext i
          dsimp [wlo, vxor, unitVec, beqFin, vzero]
          by_cases hmeq : i.1 = m
          · rw [hmeq, Nat.beq_refl]
            have hieq : i = idx := Fin.ext hmeq
            rw [hieq]
            cases w idx <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.false_xor, unitVec, beqFin, vzero, Nat.beq_refl]
          · have hne : Nat.beq i.1 m = false := by
              cases hb : Nat.beq i.1 m
              · rfl
              · exact False.elim (hmeq (Nat.eq_of_beq_eq_true hb))
            rw [hne]
            cases w idx <;> simp only [Bool.false_eq_true, ite_true, ite_false, unitVec, beqFin, vzero, idx, hne, Bool.xor_false]
        have hlhs : f w = xor (f wlo) (f (if w idx then unitVec n idx else vzero n)) :=
          (congrArg f hw_split).trans (hx _ _)
        rw [hlhs]
        have hih := ih (by omega) wlo hwlo_zero
        have hcongr : xorFin m (fun r => wlo ⟨r.1, by omega⟩ && f (unitVec n ⟨r.1, by omega⟩)) =
            xorFin m (fun r => w ⟨r.1, by omega⟩ && f (unitVec n ⟨r.1, by omega⟩)) := by
          apply xorFin_congr m
          intro r; dsimp [wlo]
          have hne : Nat.beq r.1 m = false := by
            cases hb : Nat.beq r.1 m
            · rfl
            · have e := Nat.eq_of_beq_eq_true hb; omega
          rw [hne]; rfl
        dsimp [xorFin]
        rw [hih, hcongr]
        change xor (xorFin m (fun r => w ⟨r.1, by omega⟩ && f (unitVec n ⟨r.1, by omega⟩)))
                   (f (if w idx then unitVec n idx else vzero n)) =
               xor (xorFin m (fun r => w ⟨r.1, by omega⟩ && f (unitVec n ⟨r.1, by omega⟩)))
                   (w idx && f (unitVec n idx))
        cases w idx with
        | false => simp only [Bool.false_eq_true, ite_false, h0, Bool.false_and]
        | true  => simp only [ite_true, Bool.true_and]
  exact hrec n (Nat.le_refl n) u (fun i hi => False.elim (by omega))

theorem DivisionAlg.mul_zero_right {k : Nat} (D : DivisionAlg k) (x : Vec k) :
    D.mul x (vzero k) = vzero k := by
  rw [D.mul_comm, D.mul_zero_left]

theorem DivisionAlg.tr_zero {k : Nat} (D : DivisionAlg k) : D.tr (vzero k) = false := by
  have h := D.tr_xor (vzero k) (vzero k)
  rw [vxor_self] at h
  cases hz : D.tr (vzero k) <;> rw [hz] at h <;> first | rfl | cases h

theorem DivisionAlg.tr_mul_zero_iff {k : Nat} (D : DivisionAlg k) (z : Vec k)
    (hall : ∀ i : Fin k, D.tr (D.mul z (unitVec k i)) = false) : z = vzero k := by
  cases hb : vbeq z (vzero k) with
  | true => exact (vbeq_true_iff _ _).mp hb
  | false =>
      exfalso
      rcases D.tr_nondeg z ((vbeq_false_iff _ _).mp hb) with ⟨y, hy⟩
      have hlin := linear_vec_expand (fun v => D.tr (D.mul z v))
        (by rw [D.mul_zero_right, D.tr_zero])
        (fun u v => by rw [D.mul_xor_right, D.tr_xor]) y
      rw [hy] at hlin
      have h0 : ∀ i : Fin k, (y i && D.tr (D.mul z (unitVec k i))) = false := by
        intro i; rw [hall i, Bool.and_false]
      rw [xorFin_congr k h0, xorFin_false] at hlin; cases hlin

/-- Direct trilinear formula for fieldTraceCubic D. -/
def fieldTraceLin {k : Nat} (D : DivisionAlg k) (u v w : Vec (3 * k)) : Bool :=
  let t (x y z : Vec (3 * k)) : Bool :=
    D.tr (D.mul (block0 x) (D.mul (block1 y) (block2 z)))
  xor (xor (t u v w) (t u w v))
      (xor (xor (t v u w) (t v w u))
           (xor (t w u v) (t w v u)))

theorem fieldTraceLin_zero_left {k : Nat} (D : DivisionAlg k) (v w : Vec (3 * k)) :
    fieldTraceLin D (vzero (3 * k)) v w = false := by
  have hb0 : block0 (vzero (3 * k)) = vzero k := rfl
  have hb1 : block1 (vzero (3 * k)) = vzero k := rfl
  have hb2 : block2 (vzero (3 * k)) = vzero k := rfl
  dsimp [fieldTraceLin]
  simp only [hb0, hb1, hb2, D.mul_zero_left, D.mul_zero_right, D.tr_zero, Bool.xor_false]

theorem fieldTraceLin_xor_left {k : Nat} (D : DivisionAlg k) (u1 u2 v w : Vec (3 * k)) :
    fieldTraceLin D (vxor u1 u2) v w = xor (fieldTraceLin D u1 v w) (fieldTraceLin D u2 v w) := by
  have h1 : ∀ a b : Vec (3 * k),
      D.tr (D.mul (block0 (vxor u1 u2)) (D.mul (block1 a) (block2 b))) =
      xor (D.tr (D.mul (block0 u1) (D.mul (block1 a) (block2 b))))
          (D.tr (D.mul (block0 u2) (D.mul (block1 a) (block2 b)))) := by
    intro a b
    have hb : block0 (vxor u1 u2) = vxor (block0 u1) (block0 u2) := rfl
    rw [hb, D.mul_xor_left, D.tr_xor]
  have h2 : ∀ a b : Vec (3 * k),
      D.tr (D.mul (block0 a) (D.mul (block1 (vxor u1 u2)) (block2 b))) =
      xor (D.tr (D.mul (block0 a) (D.mul (block1 u1) (block2 b))))
          (D.tr (D.mul (block0 a) (D.mul (block1 u2) (block2 b)))) := by
    intro a b
    have hb : block1 (vxor u1 u2) = vxor (block1 u1) (block1 u2) := rfl
    rw [hb, D.mul_xor_left, D.mul_xor_right, D.tr_xor]
  have h3 : ∀ a b : Vec (3 * k),
      D.tr (D.mul (block0 a) (D.mul (block1 b) (block2 (vxor u1 u2)))) =
      xor (D.tr (D.mul (block0 a) (D.mul (block1 b) (block2 u1))))
          (D.tr (D.mul (block0 a) (D.mul (block1 b) (block2 u2)))) := by
    intro a b
    have hb : block2 (vxor u1 u2) = vxor (block2 u1) (block2 u2) := rfl
    rw [hb, D.mul_xor_right, D.mul_xor_right, D.tr_xor]
  dsimp [fieldTraceLin]
  rw [h1 v w, h1 w v, h2 v w, h2 w v, h3 v w, h3 w v]
  generalize D.tr (D.mul (block0 u1) (D.mul (block1 v) (block2 w))) = a1
  generalize D.tr (D.mul (block0 u2) (D.mul (block1 v) (block2 w))) = b1
  generalize D.tr (D.mul (block0 u1) (D.mul (block1 w) (block2 v))) = a2
  generalize D.tr (D.mul (block0 u2) (D.mul (block1 w) (block2 v))) = b2
  generalize D.tr (D.mul (block0 v) (D.mul (block1 u1) (block2 w))) = a3
  generalize D.tr (D.mul (block0 v) (D.mul (block1 u2) (block2 w))) = b3
  generalize D.tr (D.mul (block0 v) (D.mul (block1 w) (block2 u1))) = a4
  generalize D.tr (D.mul (block0 v) (D.mul (block1 w) (block2 u2))) = b4
  generalize D.tr (D.mul (block0 w) (D.mul (block1 u1) (block2 v))) = a5
  generalize D.tr (D.mul (block0 w) (D.mul (block1 u2) (block2 v))) = b5
  generalize D.tr (D.mul (block0 w) (D.mul (block1 v) (block2 u1))) = a6
  generalize D.tr (D.mul (block0 w) (D.mul (block1 v) (block2 u2))) = b6
  have hx6 : ∀ p1 q1 p2 q2 p3 q3 : Bool,
      xor (xor p1 q1) (xor (xor p2 q2) (xor p3 q3)) =
      xor (xor p1 (xor p2 p3)) (xor q1 (xor q2 q3)) := by
    intro p1 q1 p2 q2 p3 q3
    cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> cases p3 <;> cases q3 <;> rfl
  have hx2 : ∀ p1 q1 p2 q2 : Bool,
      xor (xor p1 q1) (xor p2 q2) = xor (xor p1 p2) (xor q1 q2) := by
    intro p1 q1 p2 q2
    cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl
  rw [hx2 a1 b1 a2 b2, hx2 a3 b3 a4 b4, hx2 a5 b5 a6 b6,
      hx2 (xor a3 a4) (xor b3 b4) (xor a5 a6) (xor b5 b6),
      hx2 (xor a1 a2) (xor b1 b2)]

theorem fieldTraceLin_sym13 {k : Nat} (D : DivisionAlg k) (u v w : Vec (3 * k)) :
    fieldTraceLin D u v w = fieldTraceLin D w v u := by
  dsimp [fieldTraceLin]
  generalize D.tr (D.mul (block0 u) (D.mul (block1 v) (block2 w))) = t1
  generalize D.tr (D.mul (block0 u) (D.mul (block1 w) (block2 v))) = t2
  generalize D.tr (D.mul (block0 v) (D.mul (block1 u) (block2 w))) = t3
  generalize D.tr (D.mul (block0 v) (D.mul (block1 w) (block2 u))) = t4
  generalize D.tr (D.mul (block0 w) (D.mul (block1 u) (block2 v))) = t5
  generalize D.tr (D.mul (block0 w) (D.mul (block1 v) (block2 u))) = t6
  cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl

theorem contractMat_fieldTrace_vec {k : Nat} (D : DivisionAlg k) (a x : Vec (3 * k)) (b : Fin (3 * k)) :
    matVecMul (contractMat (fieldTraceCubic D) a) x b =
    fieldTraceLin D a (unitVec (3 * k) b) x := by
  dsimp [matVecMul, contractMat, fieldTraceCubic]
  have hinner : ∀ c : Fin (3 * k),
      xorFin (3 * k) (fun r => a r && fieldTraceEval D r b c) =
      fieldTraceLin D a (unitVec (3 * k) b) (unitVec (3 * k) c) := by
    intro c
    exact (linear_vec_expand (fun u => fieldTraceLin D u (unitVec (3 * k) b) (unitVec (3 * k) c))
      (fieldTraceLin_zero_left D _ _) (fun u1 u2 => fieldTraceLin_xor_left D u1 u2 _ _) a).symm
  have h1 : ∀ c : Fin (3 * k),
      (xorFin (3 * k) (fun r => a r && fieldTraceEval D r b c) && x c) =
      (x c && fieldTraceLin D (unitVec (3 * k) c) (unitVec (3 * k) b) a) := by
    intro c
    rw [hinner c, fieldTraceLin_sym13, Bool.and_comm]
  rw [xorFin_congr (3 * k) h1,
      ← linear_vec_expand (fun w => fieldTraceLin D w (unitVec (3 * k) b) a)
          (fieldTraceLin_zero_left D _ _) (fun w1 w2 => fieldTraceLin_xor_left D w1 w2 _ _) x,
      fieldTraceLin_sym13]

/-- Theorem (A2-5): For ANY F_2-division algebra D of dimension k and ANY nonzero
    vector a : Vec (3*k), the contraction matrix contractMat (fieldTraceCubic D) a
    has F_2-rank at least 2*k! -/
theorem fieldTraceCubic_rank_ge_2k {k : Nat} (D : DivisionAlg k)
    (a : Vec (3 * k)) (ha : a ≠ vzero (3 * k)) :
    2 * k ≤ matRank (contractMat (fieldTraceCubic D) a) := by
  let M := contractMat (fieldTraceCubic D) a
  -- Step 1: Any x in ker(M) satisfies the three pairwise cross-multiplication equations.
  have hker_eqs : ∀ x : Vec (3 * k), matVecMul M x = vzero (3 * k) →
      D.mul (block1 a) (block2 x) = D.mul (block1 x) (block2 a) ∧
      D.mul (block0 a) (block2 x) = D.mul (block0 x) (block2 a) ∧
      D.mul (block0 a) (block1 x) = D.mul (block0 x) (block1 a) := by
    intro x hx
    have hEq_of_xor : ∀ u v : Vec k, vxor u v = vzero k → u = v := by
      intro u v huv; funext i
      have hi := congrFun huv i; dsimp [vxor, vzero] at hi
      cases hu : u i <;> cases hv : v i <;> rw [hu, hv] at hi <;> first | rfl | cases hi
    refine ⟨hEq_of_xor _ _ (D.tr_mul_zero_iff _ ?_),
            hEq_of_xor _ _ (D.tr_mul_zero_iff _ ?_),
            hEq_of_xor _ _ (D.tr_mul_zero_iff _ ?_)⟩
    · intro i
      let b : Fin (3 * k) := ⟨i.1, by omega⟩
      have hb := congrFun hx b
      rw [contractMat_fieldTrace_vec] at hb
      have hb0 : block0 (unitVec (3 * k) b) = unitVec k i := by
        funext j; dsimp [block0, unitVec, beqFin, b]
      have hb1 : block1 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block1, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq (k + j.1) i.1
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      have hb2 : block2 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block2, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq (2 * k + j.1) i.1
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      dsimp [fieldTraceLin, vzero] at hb
      simp only [hb0, hb1, hb2, D.mul_zero_left, D.mul_zero_right, D.tr_zero, Bool.xor_false, Bool.false_xor] at hb
      rw [D.mul_xor_left, D.tr_xor, D.mul_comm _ (unitVec k i), D.mul_comm _ (unitVec k i)]
      exact hb
    · intro i
      let b : Fin (3 * k) := ⟨k + i.1, by omega⟩
      have hb := congrFun hx b
      rw [contractMat_fieldTrace_vec] at hb
      have hb0 : block0 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block0, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq j.1 (k + i.1)
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      have hb1 : block1 (unitVec (3 * k) b) = unitVec k i := by
        funext j; dsimp [block1, unitVec, beqFin, b]
        cases h1 : Nat.beq (k + j.1) (k + i.1) <;> cases h2 : Nat.beq j.1 i.1
        · rfl
        · have e := Nat.eq_of_beq_eq_true h2; rw [e, Nat.beq_refl] at h1; cases h1
        · have e := Nat.eq_of_beq_eq_true h1; have e' : j.1 = i.1 := by omega
          rw [e', Nat.beq_refl] at h2; cases h2
        · rfl
      have hb2 : block2 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block2, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq (2 * k + j.1) (k + i.1)
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      dsimp [fieldTraceLin, vzero] at hb
      simp only [hb0, hb1, hb2, D.mul_zero_left, D.mul_zero_right, D.tr_zero, Bool.xor_false, Bool.false_xor] at hb
      rw [D.mul_xor_left, D.tr_xor]
      have ha1 : D.mul (block0 a) (D.mul (unitVec k i) (block2 x)) =
                 D.mul (D.mul (block0 a) (block2 x)) (unitVec k i) := by
        rw [D.mul_comm (unitVec k i), ← D.mul_assoc]
      have ha2 : D.mul (block0 x) (D.mul (unitVec k i) (block2 a)) =
                 D.mul (D.mul (block0 x) (block2 a)) (unitVec k i) := by
        rw [D.mul_comm (unitVec k i), ← D.mul_assoc]
      rw [← ha1, ← ha2]
      exact hb
    · intro i
      let b : Fin (3 * k) := ⟨2 * k + i.1, by omega⟩
      have hb := congrFun hx b
      rw [contractMat_fieldTrace_vec] at hb
      have hb0 : block0 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block0, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq j.1 (2 * k + i.1)
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      have hb1 : block1 (unitVec (3 * k) b) = vzero k := by
        funext j; dsimp [block1, unitVec, beqFin, vzero, b]
        cases hq : Nat.beq (k + j.1) (2 * k + i.1)
        · rfl
        · have e := Nat.eq_of_beq_eq_true hq; omega
      have hb2 : block2 (unitVec (3 * k) b) = unitVec k i := by
        funext j; dsimp [block2, unitVec, beqFin, b]
        cases h1 : Nat.beq (2 * k + j.1) (2 * k + i.1) <;> cases h2 : Nat.beq j.1 i.1
        · rfl
        · have e := Nat.eq_of_beq_eq_true h2; rw [e, Nat.beq_refl] at h1; cases h1
        · have e := Nat.eq_of_beq_eq_true h1; have e' : j.1 = i.1 := by omega
          rw [e', Nat.beq_refl] at h2; cases h2
        · rfl
      dsimp [fieldTraceLin, vzero] at hb
      simp only [hb0, hb1, hb2, D.mul_zero_left, D.mul_zero_right, D.tr_zero, Bool.xor_false, Bool.false_xor] at hb
      rw [D.mul_xor_left, D.tr_xor]
      rw [D.mul_assoc, D.mul_assoc]
      exact hb
  -- Step 2: Generic rank-bound helper: if projection P : Mat k (3*k) is injective on ker(M),
  -- then matNullity M <= k, hence 2*k <= matRank M.
  have hproj_bound : ∀ (P : Mat k (3 * k)),
      (∀ x : Vec (3 * k), matVecMul M x = vzero (3 * k) → matVecMul P x = vzero k → x = vzero (3 * k)) →
      2 * k ≤ matRank M := by
    intro P hinj
    let kc := rref_kernel_basis M
    let B : Mat k kc.free := matMulRect P kc.basis
    have hB_ker0 : ∀ z : Vec kc.free, matVecMul B z = vzero k → z = vzero kc.free := by
      intro z hBz
      let x := matVecMul kc.basis z
      have hMx : matVecMul M x = vzero (3 * k) := by
        dsimp [x]; rw [← matMulRect_vec, kc.kernel_sound]
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
      have hPx : matVecMul P x = vzero k := by
        dsimp [x]; rw [← matMulRect_vec]; exact hBz
      have hx0 : x = vzero (3 * k) := hinj x hMx hPx
      have hcb : matMulRect kc.coord kc.basis = idMat kc.free := by
        funext i j; dsimp [matMulRect, idMat]
        have h1 : ∀ r : Fin (3 * k), (kc.coord i r && kc.basis r j) =
            (beqFin (kc.freeCols i) r && kc.basis r j) := by
          intro r; rw [kc.coord_def, beqFin_comm]
        rw [xorFin_congr (3 * k) h1, xorFin_delta_left, kc.basis_free_diag]
      have hz : matVecMul (matMulRect kc.coord kc.basis) z = vzero kc.free := by
        rw [matMulRect_vec]; change matVecMul kc.coord x = vzero kc.free
        rw [hx0, matVecMul_zero]
      rw [hcb, matVecMul_id] at hz; exact hz
    have hB_null0 : matNullity B = 0 := by
      cases hn : matNullity B with
      | zero => rfl
      | succ _ =>
          rcases exists_nonzero_ker B (by omega) with ⟨z, hz, hne⟩
          exact False.elim (hne (hB_ker0 z hz))
    have hrnB := (rank_nullity_rect B).1
    have hleB := matRank_le_rows B
    have hrnM := (rank_nullity_rect M).1
    have hfree : kc.free = matNullity M := rfl
    omega
  -- Helper: assemble x = 0 from block0 x = 0, block1 x = 0, block2 x = 0.
  have hblocks_zero : ∀ x : Vec (3 * k),
      block0 x = vzero k → block1 x = vzero k → block2 x = vzero k → x = vzero (3 * k) := by
    intro x h0 h1 h2; funext ⟨r, hr⟩
    by_cases c0 : r < k
    · exact congrFun h0 ⟨r, c0⟩
    · by_cases c1 : r < 2 * k
      · have h := congrFun h1 ⟨r - k, by omega⟩
        dsimp [block1, vzero] at h
        have hv : k + (r - k) = r := by omega
        have heq : (⟨k + (r - k), by omega⟩ : Fin (3 * k)) = ⟨r, hr⟩ := Fin.ext hv
        rw [heq] at h; exact h
      · have h := congrFun h2 ⟨r - 2 * k, by omega⟩
        dsimp [block2, vzero] at h
        have hv : 2 * k + (r - 2 * k) = r := by omega
        have heq : (⟨2 * k + (r - 2 * k), by omega⟩ : Fin (3 * k)) = ⟨r, hr⟩ := Fin.ext hv
        rw [heq] at h; exact h
  have hmul_cancel : ∀ u v : Vec k, u ≠ vzero k → D.mul u v = vzero k → v = vzero k := by
    intro u v hu huv
    cases hb : vbeq v (vzero k) with
    | true => exact (vbeq_true_iff _ _).mp hb
    | false => exact False.elim (D.no_zero_div u v hu ((vbeq_false_iff _ _).mp hb) huv)
  -- Step 3: Split on which block of a is nonzero!
  cases h0 : vbeq (block0 a) (vzero k) with
  | false =>
      have ha0 : block0 a ≠ vzero k := (vbeq_false_iff _ _).mp h0
      let P0 : Mat k (3 * k) := fun i j => beqFin ⟨i.1, by omega⟩ j
      apply hproj_bound P0
      intro x hMx hP0x
      have hx0 : block0 x = vzero k := by
        funext i; have hi := congrFun hP0x i
        dsimp [P0, matVecMul, vzero] at hi
        rw [xorFin_delta_left] at hi; exact hi
      rcases hker_eqs x hMx with ⟨_, heq2, heq1⟩
      rw [hx0, D.mul_zero_left] at heq1 heq2
      exact hblocks_zero x hx0 (hmul_cancel (block0 a) (block1 x) ha0 heq1)
                               (hmul_cancel (block0 a) (block2 x) ha0 heq2)
  | true =>
      have ha0 : block0 a = vzero k := (vbeq_true_iff _ _).mp h0
      cases h1 : vbeq (block1 a) (vzero k) with
      | false =>
          have ha1 : block1 a ≠ vzero k := (vbeq_false_iff _ _).mp h1
          let P1 : Mat k (3 * k) := fun i j => beqFin ⟨k + i.1, by omega⟩ j
          apply hproj_bound P1
          intro x hMx hP1x
          have hx1 : block1 x = vzero k := by
            funext i; have hi := congrFun hP1x i
            dsimp [P1, matVecMul, vzero] at hi
            rw [xorFin_delta_left] at hi; exact hi
          rcases hker_eqs x hMx with ⟨heq0, _, heq2⟩
          rw [hx1, D.mul_zero_left] at heq0
          rw [hx1, D.mul_zero_right] at heq2
          exact hblocks_zero x
            (hmul_cancel (block1 a) (block0 x) ha1 (by rw [D.mul_comm]; exact heq2.symm))
            hx1
            (hmul_cancel (block1 a) (block2 x) ha1 heq0)
      | true =>
          have ha1 : block1 a = vzero k := (vbeq_true_iff _ _).mp h1
          have ha2 : block2 a ≠ vzero k := by
            intro ha20; exact ha (hblocks_zero a ha0 ha1 ha20)
          let P2 : Mat k (3 * k) := fun i j => beqFin ⟨2 * k + i.1, by omega⟩ j
          apply hproj_bound P2
          intro x hMx hP2x
          have hx2 : block2 x = vzero k := by
            funext i; have hi := congrFun hP2x i
            dsimp [P2, matVecMul, vzero] at hi
            rw [xorFin_delta_left] at hi; exact hi
          rcases hker_eqs x hMx with ⟨heq0, heq1, _⟩
          rw [hx2, D.mul_zero_right] at heq0 heq1
          exact hblocks_zero x
            (hmul_cancel (block2 a) (block0 x) ha2 (by rw [D.mul_comm]; exact heq1.symm))
            (hmul_cancel (block2 a) (block1 x) ha2 (by rw [D.mul_comm]; exact heq0.symm))
            hx2

/-- Complete end-to-end Theorem 4 for EVERY division algebra D : DivisionAlg k (k >= 1):
    every odd parity list S representing fieldTraceCubic D satisfies both the exact
    binary digit-sum Griesmer bound 7k + 1 - s_2(k) and the odd-rounded defect bound
    (6k + 1) + 2 * ceil((k - s_2(k)) / 2) <= |S|. -/
theorem fieldTraceCubic_defect_lower_bound {k : Nat} (hk : 1 ≤ k) (D : DivisionAlg k)
    (S : List (Vec (3 * k))) (hrep : RepresentsPureCubic S (fieldTraceCubic D))
    (hodd : S.length % 2 = 1) :
    7 * k + 1 - popCountNat k ≤ S.length ∧
    6 * k + 1 + 2 * ((k - popCountNat k + 1) / 2) ≤ S.length :=
  uniform_rank_2k_defect_exact hk (fieldTraceCubic D) (fieldTraceCubic_rank_ge_2k D) S hrep hodd

/-- Concrete k = 2 corollary for GF(4): every odd parity list for fieldTraceCubic gf4Alg
    has length >= 15 (strict OP5 defect >= 2 from Griesmer alone). -/
theorem gf4_defect_lower_bound (S : List (Vec 6))
    (hrep : RepresentsPureCubic S (fieldTraceCubic gf4Alg)) (hodd : S.length % 2 = 1) :
    15 ≤ S.length := by
  have h := (fieldTraceCubic_defect_lower_bound (by omega) gf4Alg S hrep hodd).2
  have hp : popCountNat 2 = 1 := rfl
  rw [hp] at h; omega

/-! ### 4d. Universal Exact Slice-Rank Formula for Self-Dual Codes (S4.2) -/

/-- Contracted bilinear form matrix T_C(c) on a [2m, m] self-dual code C:
    entry (a, b) is vtriple (rowCombo C.G c) (C.G a) (C.G b). -/
def codeContractMat {m : Nat} (C : SelfDualCode m) (c : Vec m) : Mat m m :=
  fun a b => vtriple (rowCombo C.G c) (C.G a) (C.G b)

/-- Matrix whose kernel is the subcode C[S] = {a : Vec m | supp(rowCombo C.G a) <= supp(rowCombo C.G c)}. -/
def subcodeSuppMat {m : Nat} (C : SelfDualCode m) (c : Vec m) : Mat (2 * m) m :=
  fun j a => if rowCombo C.G c j then false else C.G a j

/-- Universal Exact Slice-Rank Formula for Self-Dual Codes (S4.2):
    For EVERY [2m, m] self-dual code C and EVERY codeword u = rowCombo C.G c of weight w,
      rank(T_C(u)) + 2 * dim(C[supp(u)]) = w. -/
theorem self_dual_contract_rank_formula {m : Nat} (C : SelfDualCode m) (c : Vec m) :
    matRank (codeContractMat C c) + 2 * matNullity (subcodeSuppMat C c) =
      vweight (rowCombo C.G c) := by
  let u : Vec (2 * m) := rowCombo C.G c
  let supp := activeList (2 * m) u
  let w : Nat := supp.length
  have hw_eq : w = vweight u := activeList_length (2 * m) u
  let GS : Mat m w := fun a j => C.G a (supp[j.1])
  -- Helper: pad any y : Vec w by zeros outside supp into Vec (2*m).
  let pad : Vec w → Vec (2 * m) := fun y j =>
    match findFin w (fun i => beqFin (supp[i.1]) j) with
    | some i => y i
    | none   => false
  -- Distinctness of activeList indices (proved cleanly via structural recursion on t).
  have hsupp_inj : ∀ i1 i2 : Fin w, supp[i1.1] = supp[i2.1] → i1 = i2 := by
    have haux : ∀ (t : Nat) (v : Vec t) (p1 p2 : Nat)
        (hp1 : p1 < (activeList t v).length) (hp2 : p2 < (activeList t v).length),
        (activeList t v)[p1]'hp1 = (activeList t v)[p2]'hp2 → p1 = p2 := by
      intro t
      induction t with
      | zero => intro _ _ _ hp1 _ _; dsimp [activeList] at hp1; cases hp1
      | succ t ih =>
          intro v p1 p2 hp1 hp2 heq
          let vlo : Vec t := fun j => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩
          cases hv : v ⟨t, Nat.lt_succ_self t⟩ with
          | false =>
              have hdef : activeList (t + 1) v =
                  (activeList t vlo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
                dsimp [activeList]; rw [hv]; rfl
              have h1 : p1 < (activeList t vlo).length := by rw [hdef, List.length_map] at hp1; exact hp1
              have h2 : p2 < (activeList t vlo).length := by rw [hdef, List.length_map] at hp2; exact hp2
              simp only [hdef, List.getElem_map] at heq
              have hv := congrArg Fin.val heq; dsimp only at hv
              exact ih vlo p1 p2 h1 h2 (Fin.ext hv)
          | true =>
              have hdef : activeList (t + 1) v =
                  ⟨t, Nat.lt_succ_self t⟩ :: (activeList t vlo).map (fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
                dsimp [activeList]; rw [hv]; rfl
              cases p1 with
              | zero =>
                  cases p2 with
                  | zero => rfl
                  | succ q2 =>
                      have h2 : q2 < (activeList t vlo).length := by
                        rw [hdef, List.length_cons, List.length_map] at hp2; omega
                      simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at heq
                      have hval := congrArg Fin.val heq
                      have hlt := ((activeList t vlo)[q2]'h2).2
                      dsimp only at hval; omega
              | succ q1 =>
                  cases p2 with
                  | zero =>
                      have h1 : q1 < (activeList t vlo).length := by
                        rw [hdef, List.length_cons, List.length_map] at hp1; omega
                      simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at heq
                      have hval := congrArg Fin.val heq
                      have hlt := ((activeList t vlo)[q1]'h1).2
                      dsimp only at hval; omega
                  | succ q2 =>
                      have h1 : q1 < (activeList t vlo).length := by
                        rw [hdef, List.length_cons, List.length_map] at hp1; omega
                      have h2 : q2 < (activeList t vlo).length := by
                        rw [hdef, List.length_cons, List.length_map] at hp2; omega
                      simp only [hdef, List.getElem_cons_succ, List.getElem_map] at heq
                      have hv := congrArg Fin.val heq; dsimp only at hv
                      have hq := ih vlo q1 q2 h1 h2 (Fin.ext hv)
                      omega
    intro i1 i2 h; exact Fin.ext (haux (2 * m) u i1.1 i2.1 i1.2 i2.2 h)
  have hpad_on_supp : ∀ (y : Vec w) (i : Fin w), pad y (supp[i.1]) = y i := by
    intro y i; dsimp [pad]
    cases hf : findFin w (fun j => beqFin (supp[j.1]) (supp[i.1])) with
    | some j =>
        have hs := (beqFin_true_iff _ _).mp
          (findFin_some w (fun j => beqFin (supp[j.1]) (supp[i.1])) j hf)
        rw [hsupp_inj j i hs]
    | none =>
        have hno := findFin_none w _ hf i
        rw [beqFin_self] at hno; cases hno
  have hpad_off_supp : ∀ (y : Vec w) (j : Fin (2 * m)), u j = false → pad y j = false := by
    intro y j hj; dsimp [pad]
    cases hf : findFin w (fun i => beqFin (supp[i.1]) j) with
    | none => rfl
    | some i =>
        have hs := (beqFin_true_iff _ _).mp
          (findFin_some w (fun i => beqFin (supp[i.1]) j) i hf)
        have ht := activeList_true (2 * m) u i
        rw [hs, hj] at ht; cases ht
  have hpad_mul : ∀ (y : Vec w), matVecMul C.G (pad y) = matVecMul GS y := by
    intro y; funext a
    dsimp [matVecMul, GS]
    have hmask : ∀ j : Fin (2 * m), (C.G a j && pad y j) = (u j && (C.G a j && pad y j)) := by
      intro j
      cases huj : u j with
      | true => rfl
      | false => rw [hpad_off_supp y j huj, Bool.and_false, Bool.false_and]
    rw [xorFin_congr (2 * m) hmask, xorFin_activeList (2 * m) u (fun j => C.G a j && pad y j)]
    apply xorFin_congr w
    intro i; rw [hpad_on_supp y i]
  -- Step 1: codeContractMat C c = GS * GS^T.
  have hgram : codeContractMat C c = matMulRect GS (matTrans GS) := by
    funext a b
    dsimp [codeContractMat, vtriple, matMulRect, matTrans, GS]
    have h1 : ∀ j : Fin (2 * m), (u j && C.G a j && C.G b j) = (u j && (C.G a j && C.G b j)) :=
      fun j => Bool.and_assoc _ _ _
    rw [xorFin_congr (2 * m) h1, xorFin_activeList (2 * m) u (fun j => C.G a j && C.G b j)]
  -- Step 2: matNullity GS = matNullity (subcodeSuppMat C c) (isomorphism y <-> a via pad / rowCombo).
  let kcGS := rref_kernel_basis GS
  let kcZ  := rref_kernel_basis (subcodeSuppMat C c)
  have hZ_char : ∀ a : Vec m, matVecMul (subcodeSuppMat C c) a = vzero (2 * m) ↔
      ∀ j : Fin (2 * m), u j = false → rowCombo C.G a j = false := by
    intro a; constructor
    · intro h j hj
      have hj' := congrFun h j
      dsimp [matVecMul, subcodeSuppMat, vzero] at hj'
      change xorFin m (fun i => (if u j then false else C.G i j) && a i) = false at hj'
      rw [hj] at hj'; simp only [Bool.false_eq_true, ite_false] at hj'
      exact hj'
    · intro h; funext j
      dsimp [matVecMul, subcodeSuppMat, vzero]
      change xorFin m (fun i => (if u j then false else C.G i j) && a i) = false
      cases huj : u j with
      | true =>
          simp only [ite_true, Bool.false_and]
          exact xorFin_false m
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact h j huj
  -- Map ker(Z) -> ker(GS) via a |-> (rowCombo C.G a)|_supp = GS^T a.
  have hZ_to_GS : ∀ a : Vec m, matVecMul (subcodeSuppMat C c) a = vzero (2 * m) →
      matVecMul GS (matVecMul (matTrans GS) a) = vzero m := by
    intro a ha
    have hsupp := (hZ_char a).mp ha
    have hpad_eq : pad (matVecMul (matTrans GS) a) = rowCombo C.G a := by
      funext j
      cases huj : u j with
      | false => rw [hpad_off_supp _ j huj, hsupp j huj]
      | true =>
          -- j is in activeList (2*m) u!
          have hin : ∃ i : Fin w, supp[i.1] = j := by
            cases hf : findFin w (fun i => beqFin (supp[i.1]) j) with
            | some i => exact ⟨i, (beqFin_true_iff _ _).mp (findFin_some w (fun i => beqFin (supp[i.1]) j) i hf)⟩
            | none =>
                exfalso
                have hno := findFin_none w (fun i => beqFin (supp[i.1]) j) hf
                have hcnt := countFin_activeList (2 * m) u (fun q => beqFin q j)
                have hleft : countFin (2 * m) (fun q => u q && beqFin q j) = 1 := by
                  have h1 : ∀ q : Fin (2 * m), (u q && beqFin q j) = beqFin q j := by
                    intro q; cases hb : beqFin q j with
                    | false => rw [Bool.and_false]
                    | true => rw [(beqFin_true_iff q j).mp hb, huj]; rfl
                  rw [countFin_congr (2 * m) h1, countFin_delta]
                have hright : countFin w (fun i => beqFin (supp[i.1]) j) = 0 := by
                  rw [countFin_congr w hno, countFin_false]
                rw [hleft, hright] at hcnt; cases hcnt
          rcases hin with ⟨i, hi⟩
          rw [← hi, hpad_on_supp]; rfl
    rw [← hpad_mul, hpad_eq]
    exact self_orth_ker C.self_orth a
  have hZ_to_GS_inj : ∀ a : Vec m, matVecMul (subcodeSuppMat C c) a = vzero (2 * m) →
      matVecMul (matTrans GS) a = vzero w → a = vzero m := by
    intro a ha h0
    apply self_dual_rowCombo_inj C
    have hsupp := (hZ_char a).mp ha
    funext j
    cases huj : u j with
    | false => exact hsupp j huj
    | true =>
        cases hf : findFin w (fun i => beqFin (supp[i.1]) j) with
        | some i =>
            have hs := (beqFin_true_iff _ _).mp (findFin_some w (fun i => beqFin (supp[i.1]) j) i hf)
            have hi := congrFun h0 i
            rw [← hs]; exact hi
        | none =>
            exfalso
            have hno := findFin_none w (fun i => beqFin (supp[i.1]) j) hf
            have hcnt := countFin_activeList (2 * m) u (fun q => beqFin q j)
            have hleft : countFin (2 * m) (fun q => u q && beqFin q j) = 1 := by
              have h1 : ∀ q : Fin (2 * m), (u q && beqFin q j) = beqFin q j := by
                intro q; cases hb : beqFin q j with
                | false => rw [Bool.and_false]
                | true => rw [(beqFin_true_iff q j).mp hb, huj]; rfl
              rw [countFin_congr (2 * m) h1, countFin_delta]
            have hright : countFin w (fun i => beqFin (supp[i.1]) j) = 0 := by
              rw [countFin_congr w hno, countFin_false]
            rw [hleft, hright] at hcnt; cases hcnt
  -- Constructive inverse lift: for any y in ker(GS), pad y is in ker(C.G), so by
  -- self-duality there is a unique a : Vec m with rowCombo C.G a = pad y!
  have hGS_lift : ∀ y : Vec w, matVecMul GS y = vzero m →
      ∃ a : Vec m, rowCombo C.G a = pad y ∧ matVecMul (matTrans GS) a = y ∧
        matVecMul (subcodeSuppMat C c) a = vzero (2 * m) := by
    intro y hy
    have hCG : matVecMul C.G (pad y) = vzero m := by rw [hpad_mul, hy]
    rcases self_dual_rowSpan_eq_ker C (pad y) hCG with ⟨a, ha⟩
    refine ⟨a, ha, ?_, ?_⟩
    · funext i
      have h1 : matVecMul (matTrans GS) a i = rowCombo C.G a (supp[i.1]) := rfl
      rw [h1, ha, hpad_on_supp]
    · exact (hZ_char a).mpr (fun j hj => by rw [ha, hpad_off_supp y j hj])
  -- Prove kcZ.free <= kcGS.free via injective linear map kcGS.coord * GS^T * kcZ.basis.
  have hZ_le_GS : kcZ.free ≤ kcGS.free := by
    let M1 : Mat kcGS.free kcZ.free := matMulRect kcGS.coord (matMulRect (matTrans GS) kcZ.basis)
    have hker0 : ∀ z : Vec kcZ.free, matVecMul M1 z = vzero kcGS.free → z = vzero kcZ.free := by
      intro z hz
      let a := matVecMul kcZ.basis z
      have hZa : matVecMul (subcodeSuppMat C c) a = vzero (2 * m) := by
        dsimp [a]; rw [← matMulRect_vec, kcZ.kernel_sound]
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
      have hGSy : matVecMul GS (matVecMul (matTrans GS) a) = vzero m := hZ_to_GS a hZa
      have hrec := kcGS.kernel_complete (matVecMul (matTrans GS) a) hGSy
      have hcoord0 : matVecMul kcGS.coord (matVecMul (matTrans GS) a) = vzero kcGS.free := by
        dsimp [a]; rw [← matMulRect_vec, ← matMulRect_vec, matMulRect_assoc]; exact hz
      rw [hcoord0, matVecMul_zero] at hrec
      have ha0 : a = vzero m := hZ_to_GS_inj a hZa hrec.symm
      have hcb : matMulRect kcZ.coord kcZ.basis = idMat kcZ.free := by
        funext i j; dsimp [matMulRect, idMat]
        have h1 : ∀ r : Fin m, (kcZ.coord i r && kcZ.basis r j) =
            (beqFin (kcZ.freeCols i) r && kcZ.basis r j) := by
          intro r; rw [kcZ.coord_def, beqFin_comm]
        rw [xorFin_congr m h1, xorFin_delta_left, kcZ.basis_free_diag]
      have hz0 : matVecMul (matMulRect kcZ.coord kcZ.basis) z = vzero kcZ.free := by
        rw [matMulRect_vec]; change matVecMul kcZ.coord a = vzero kcZ.free
        rw [ha0, matVecMul_zero]
      rw [hcb, matVecMul_id] at hz0; exact hz0
    have hnull0 : matNullity M1 = 0 := by
      cases hn : matNullity M1 with
      | zero => rfl
      | succ _ =>
          rcases exists_nonzero_ker M1 (by omega) with ⟨z, hz, hne⟩
          exact False.elim (hne (hker0 z hz))
    have hrn := (rank_nullity_rect M1).1
    have hle := matRank_le_rows M1
    omega
  -- Prove kcGS.free <= kcZ.free AND build the lifting matrix V : Mat m kcGS.free with GS^T * V = kcGS.basis!
  have hex_V : ∃ V : Mat m kcGS.free,
      matMulRect (matTrans GS) V = kcGS.basis ∧
      matMulRect (subcodeSuppMat C c) V = zeroMat (2 * m) kcGS.free := by
    -- Build column-by-column using finite recursion on d <= kcGS.free (zero Classical.choice!).
    have hbuild : ∀ (d : Nat) (hd : d ≤ kcGS.free),
        ∃ V : Mat m d,
          (∀ (i : Fin w) (j : Fin d), matMulRect (matTrans GS) V i j = kcGS.basis i ⟨j.1, by omega⟩) ∧
          (∀ (i : Fin (2 * m)) (j : Fin d), matMulRect (subcodeSuppMat C c) V i j = false) := by
      intro d
      induction d with
      | zero =>
          intro _
          exact ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
      | succ d ih =>
          intro hd
          rcases ih (by omega) with ⟨Vlo, hVlo1, hVlo2⟩
          let col : Vec w := fun i => kcGS.basis i ⟨d, by omega⟩
          have hcol_ker : matVecMul GS col = vzero m := by
            funext a; exact congrFun (congrFun kcGS.kernel_sound a) ⟨d, by omega⟩
          rcases hGS_lift col hcol_ker with ⟨a, _, ha_gs, ha_z⟩
          let V : Mat m (d + 1) := fun r j =>
            if hj : j.1 < d then Vlo r ⟨j.1, hj⟩ else a r
          refine ⟨V, ?_, ?_⟩
          · intro i j
            by_cases hj : j.1 < d
            · have hcol_eq : (fun r => V r j) = (fun r => Vlo r ⟨j.1, hj⟩) := by
                funext r; dsimp [V]; rw [dite_eq_left hj]
              change matVecMul (matTrans GS) (fun r => V r j) i = kcGS.basis i ⟨j.1, by omega⟩
              rw [hcol_eq]; exact hVlo1 i ⟨j.1, hj⟩
            · have hcol_eq : (fun r => V r j) = a := by
                funext r; dsimp [V]; rw [dite_eq_right hj]
              change matVecMul (matTrans GS) (fun r => V r j) i = kcGS.basis i ⟨j.1, by omega⟩
              rw [hcol_eq, congrFun ha_gs i]
              have hv : j.1 = d := by omega
              have heq : (⟨d, by omega⟩ : Fin kcGS.free) = ⟨j.1, by omega⟩ := Fin.ext hv.symm
              dsimp [col]; rw [heq]
          · intro i j
            by_cases hj : j.1 < d
            · have hcol_eq : (fun r => V r j) = (fun r => Vlo r ⟨j.1, hj⟩) := by
                funext r; dsimp [V]; rw [dite_eq_left hj]
              change matVecMul (subcodeSuppMat C c) (fun r => V r j) i = false
              rw [hcol_eq]; exact hVlo2 i ⟨j.1, hj⟩
            · have hcol_eq : (fun r => V r j) = a := by
                funext r; dsimp [V]; rw [dite_eq_right hj]
              change matVecMul (subcodeSuppMat C c) (fun r => V r j) i = false
              rw [hcol_eq]; exact congrFun ha_z i
    rcases hbuild kcGS.free (Nat.le_refl _) with ⟨V, h1, h2⟩
    exact ⟨V, funext fun i => funext fun j => h1 i j, funext fun i => funext fun j => h2 i j⟩
  rcases hex_V with ⟨V, hV_gs, hV_z⟩
  have hGS_le_Z : kcGS.free ≤ kcZ.free := by
    let M2 : Mat kcZ.free kcGS.free := matMulRect kcZ.coord V
    have hker0 : ∀ z : Vec kcGS.free, matVecMul M2 z = vzero kcZ.free → z = vzero kcGS.free := by
      intro z hz
      let a := matVecMul V z
      have hZa : matVecMul (subcodeSuppMat C c) a = vzero (2 * m) := by
        dsimp [a]; rw [← matMulRect_vec, hV_z]
        funext i; dsimp [matVecMul, zeroMat, vzero]
        rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
      have hrec := kcZ.kernel_complete a hZa
      have hcoord0 : matVecMul kcZ.coord a = vzero kcZ.free := by
        dsimp [a]; rw [← matMulRect_vec]; exact hz
      rw [hcoord0, matVecMul_zero] at hrec
      have ha0 : a = vzero m := hrec.symm
      -- GS^T * a = kcGS.basis * z = 0 -> z = 0!
      have hbz0 : matVecMul kcGS.basis z = vzero w := by
        rw [← hV_gs, matMulRect_vec]; change matVecMul (matTrans GS) a = vzero w
        rw [ha0, matVecMul_zero]
      have hcb : matMulRect kcGS.coord kcGS.basis = idMat kcGS.free := by
        funext i j; dsimp [matMulRect, idMat]
        have h1 : ∀ r : Fin w, (kcGS.coord i r && kcGS.basis r j) =
            (beqFin (kcGS.freeCols i) r && kcGS.basis r j) := by
          intro r; rw [kcGS.coord_def, beqFin_comm]
        rw [xorFin_congr w h1, xorFin_delta_left, kcGS.basis_free_diag]
      have hz0 : matVecMul (matMulRect kcGS.coord kcGS.basis) z = vzero kcGS.free := by
        rw [matMulRect_vec, hbz0, matVecMul_zero]
      rw [hcb, matVecMul_id] at hz0; exact hz0
    have hnull0 : matNullity M2 = 0 := by
      cases hn : matNullity M2 with
      | zero => rfl
      | succ _ =>
          rcases exists_nonzero_ker M2 (by omega) with ⟨z, hz, hne⟩
          exact False.elim (hne (hker0 z hz))
    have hrn := (rank_nullity_rect M2).1
    have hle := matRank_le_rows M2
    omega
  have hdim_eq : kcGS.free = kcZ.free := Nat.le_antisymm hGS_le_Z hZ_le_GS
  -- Step 3: Exact kernel dimension of codeContractMat C c = GS * GS^T is kcGST.free + kcGS.free!
  let kcGST := rref_kernel_basis (matTrans GS)
  let kcM   := rref_kernel_basis (codeContractMat C c)
  let K : Mat m (kcGST.free + kcGS.free) := fun r j =>
    if hj : j.1 < kcGST.free then kcGST.basis r ⟨j.1, hj⟩
    else V r ⟨j.1 - kcGST.free, by omega⟩
  have hcb_GS : matMulRect kcGS.coord kcGS.basis = idMat kcGS.free := by
    funext i j; dsimp [matMulRect, idMat]
    have h1 : ∀ r : Fin w, (kcGS.coord i r && kcGS.basis r j) =
        (beqFin (kcGS.freeCols i) r && kcGS.basis r j) := by
      intro r; rw [kcGS.coord_def, beqFin_comm]
    rw [xorFin_congr w h1, xorFin_delta_left, kcGS.basis_free_diag]
  have hcb_GST : matMulRect kcGST.coord kcGST.basis = idMat kcGST.free := by
    funext i j; dsimp [matMulRect, idMat]
    have h1 : ∀ r : Fin m, (kcGST.coord i r && kcGST.basis r j) =
        (beqFin (kcGST.freeCols i) r && kcGST.basis r j) := by
      intro r; rw [kcGST.coord_def, beqFin_comm]
    rw [xorFin_congr m h1, xorFin_delta_left, kcGST.basis_free_diag]
  -- Every column of K is in ker(codeContractMat C c).
  have hMK : matMulRect (codeContractMat C c) K = zeroMat m (kcGST.free + kcGS.free) := by
    funext a j
    by_cases hj : j.1 < kcGST.free
    · have hcol : (fun r => K r j) = (fun r => kcGST.basis r ⟨j.1, hj⟩) := by
        funext r; dsimp [K]; rw [dite_eq_left hj]
      change matVecMul (codeContractMat C c) (fun r => K r j) a = false
      rw [hcol, hgram, matMulRect_vec]
      have h0 : matVecMul (matTrans GS) (fun r => kcGST.basis r ⟨j.1, hj⟩) = vzero w := by
        funext i; exact congrFun (congrFun kcGST.kernel_sound i) ⟨j.1, hj⟩
      rw [h0, matVecMul_zero]; rfl
    · have hcol : (fun r => K r j) = (fun r => V r ⟨j.1 - kcGST.free, by omega⟩) := by
        funext r; dsimp [K]; rw [dite_eq_right hj]
      change matVecMul (codeContractMat C c) (fun r => K r j) a = false
      rw [hcol, hgram, matMulRect_vec]
      have h1 : matVecMul (matTrans GS) (fun r => V r ⟨j.1 - kcGST.free, by omega⟩) =
          (fun i => kcGS.basis i ⟨j.1 - kcGST.free, by omega⟩) := by
        funext i; exact congrFun (congrFun hV_gs i) ⟨j.1 - kcGST.free, by omega⟩
      rw [h1]
      exact congrFun (congrFun kcGS.kernel_sound a) ⟨j.1 - kcGST.free, by omega⟩
  -- K has trivial kernel (injective).
  have hK_ker0 : ∀ z : Vec (kcGST.free + kcGS.free),
      matVecMul K z = vzero m → z = vzero (kcGST.free + kcGS.free) := by
    intro z hKz
    let z1 : Vec kcGST.free := fun j => z ⟨j.1, by omega⟩
    let z2 : Vec kcGS.free  := fun j => z ⟨kcGST.free + j.1, by omega⟩
    have hsplit_K : matVecMul K z = vxor (matVecMul kcGST.basis z1) (matVecMul V z2) := by
      have hsplit_x : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
          xorFin (a + b) f = xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                                 (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) := by
        intro a b; induction b with
        | zero => intro f; dsimp [xorFin]; rw [Bool.xor_false]
        | succ b ih =>
            intro f
            change xor (xorFin (a + b) (fun i => f ⟨i.1, by omega⟩)) (f ⟨a + b, by omega⟩) =
                   xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                       (xor (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) (f ⟨a + b, by omega⟩))
            rw [ih (fun i => f ⟨i.1, by omega⟩), Bool.xor_assoc]
      funext r; dsimp [matVecMul, vxor]
      rw [hsplit_x kcGST.free kcGS.free]
      congr 1
      · apply xorFin_congr kcGST.free; intro j; dsimp [K, z1]; rw [dite_eq_left j.2]
      · apply xorFin_congr kcGS.free; intro j; dsimp [K, z2]
        have hnot : ¬ (kcGST.free + j.1 < kcGST.free) := by omega
        rw [dite_eq_right hnot]
        have hv : kcGST.free + j.1 - kcGST.free = j.1 := by omega
        have heq : (⟨kcGST.free + j.1 - kcGST.free, by omega⟩ : Fin kcGS.free) = j := Fin.ext hv
        rw [heq]
    -- Apply GS^T: kills kcGST.basis z1 and maps V z2 -> kcGS.basis z2 = 0 -> z2 = 0!
    have hgs0 : matVecMul (matTrans GS) (matVecMul K z) = vzero w := by rw [hKz, matVecMul_zero]
    rw [hsplit_K, matVecMul_vxor, ← matMulRect_vec, kcGST.kernel_sound, ← matMulRect_vec, hV_gs] at hgs0
    have hzero_term : matVecMul (zeroMat w kcGST.free) z1 = vzero w := by
      funext i; dsimp [matVecMul, zeroMat, vzero]
      rw [xorFin_congr _ (fun _ => Bool.false_and _), xorFin_false]
    rw [hzero_term, vxor_zero_left] at hgs0
    have hz2 : z2 = vzero kcGS.free := by
      have h := congrArg (matVecMul kcGS.coord) hgs0
      rw [← matMulRect_vec, hcb_GS, matVecMul_id, matVecMul_zero] at h; exact h
    rw [hsplit_K, hz2, matVecMul_zero, vxor_zero_right] at hKz
    have hz1 : z1 = vzero kcGST.free := by
      have h := congrArg (matVecMul kcGST.coord) hKz
      rw [← matMulRect_vec, hcb_GST, matVecMul_id, matVecMul_zero] at h; exact h
    funext ⟨j, hj⟩
    by_cases hlt : j < kcGST.free
    · exact congrFun hz1 ⟨j, hlt⟩
    · have h := congrFun hz2 ⟨j - kcGST.free, by omega⟩
      dsimp [z2, vzero] at h
      have hv : kcGST.free + (j - kcGST.free) = j := by omega
      have heq : (⟨kcGST.free + (j - kcGST.free), by omega⟩ : Fin (kcGST.free + kcGS.free)) = ⟨j, hj⟩ := Fin.ext hv
      rw [heq] at h; exact h
  -- Hence kcGST.free + kcGS.free = matRank K <= kcM.free!
  have hK_le_M : kcGST.free + kcGS.free ≤ kcM.free := by
    have hK_fac : K = matMulRect kcM.basis (matMulRect kcM.coord K) := by
      funext r j
      have hMcol : matVecMul (codeContractMat C c) (fun s => K s j) = vzero m := by
        funext a; exact congrFun (congrFun hMK a) j
      exact (congrFun (kcM.kernel_complete (fun s => K s j) hMcol) r).symm
    have hK_rk_le : matRank K ≤ kcM.free := by
      have h1 : matRank K = matRank (matTrans K) := (matRank_trans K).symm
      have h2 : matTrans (matMulRect kcM.basis (matMulRect kcM.coord K)) =
          matMulRect (matTrans (matMulRect kcM.coord K)) (matTrans kcM.basis) := by
        funext j r; dsimp [matTrans, matMulRect]
        exact xorFin_congr kcM.free (fun s => Bool.and_comm _ _)
      rw [h1, hK_fac, h2]
      have h3 := matRank_mul_le_right (matTrans (matMulRect kcM.coord K)) (matTrans kcM.basis)
      have h4 := matRank_le_cols kcM.basis
      rw [matRank_trans] at h3; omega
    have hK_null0 : matNullity K = 0 := by
      cases hn : matNullity K with
      | zero => rfl
      | succ _ =>
          rcases exists_nonzero_ker K (by omega) with ⟨z, hz, hne⟩
          exact False.elim (hne (hK_ker0 z hz))
    have hrnK := (rank_nullity_rect K).1
    omega
  -- Conversely, every x in ker(codeContractMat C c) lies in im(K), so kcM.free <= kcGST.free + kcGS.free!
  have hM_le_K : kcM.free ≤ kcGST.free + kcGS.free := by
    -- Explicit linear coordinate map L : Mat (kcGST.free + kcGS.free) m sending x in ker(M) -> z with K * z = x!
    let A2 : Mat kcGS.free m := matMulRect kcGS.coord (matTrans GS)
    let A1 : Mat kcGST.free m := fun i r =>
      xor (kcGST.coord i r) (matMulRect (matMulRect kcGST.coord V) A2 i r)
    let L : Mat (kcGST.free + kcGS.free) m := fun i r =>
      if hi : i.1 < kcGST.free then A1 ⟨i.1, hi⟩ r
      else A2 ⟨i.1 - kcGST.free, by omega⟩ r
    have hKL_id : ∀ x : Vec m, matVecMul (codeContractMat C c) x = vzero m →
        matVecMul K (matVecMul L x) = x := by
      intro x hx
      have hGS_ker : matVecMul GS (matVecMul (matTrans GS) x) = vzero m := by
        rw [← matMulRect_vec, ← hgram]; exact hx
      let z2 : Vec kcGS.free := matVecMul A2 x
      have hrem : matVecMul (matTrans GS) (vxor x (matVecMul V z2)) = vzero w := by
        rw [matVecMul_vxor, ← matMulRect_vec, hV_gs]
        dsimp [z2, A2]; rw [matMulRect_vec]
        rw [kcGS.kernel_complete (matVecMul (matTrans GS) x) hGS_ker, vxor_self]
      let z1 : Vec kcGST.free := matVecMul A1 x
      have hz1_eq : z1 = matVecMul kcGST.coord (vxor x (matVecMul V z2)) := by
        dsimp [z1, z2]
        rw [matVecMul_vxor, ← matMulRect_vec kcGST.coord V, ← matMulRect_vec (matMulRect kcGST.coord V) A2]
        funext i
        dsimp [matVecMul, vxor, A1]
        rw [← xorFin_xor]
        apply xorFin_congr m
        intro r
        cases kcGST.coord i r <;> cases matMulRect (matMulRect kcGST.coord V) A2 i r <;> cases x r <;> rfl
      have hsplit_L : matVecMul K (matVecMul L x) =
          vxor (matVecMul kcGST.basis z1) (matVecMul V z2) := by
        have hsplit_x : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
            xorFin (a + b) f = xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                                   (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) := by
          intro a b; induction b with
          | zero => intro f; dsimp [xorFin]; rw [Bool.xor_false]
          | succ b ih =>
              intro f
              change xor (xorFin (a + b) (fun i => f ⟨i.1, by omega⟩)) (f ⟨a + b, by omega⟩) =
                     xor (xorFin a (fun i => f ⟨i.1, by omega⟩))
                         (xor (xorFin b (fun i => f ⟨a + i.1, by omega⟩)) (f ⟨a + b, by omega⟩))
              rw [ih (fun i => f ⟨i.1, by omega⟩), Bool.xor_assoc]
        funext r; dsimp [matVecMul, vxor]
        rw [hsplit_x kcGST.free kcGS.free]
        congr 1
        · apply xorFin_congr kcGST.free; intro j; dsimp [K, L, z1]
          rw [dite_eq_left j.2]
          congr 1; apply xorFin_congr m; intro s; rw [dite_eq_left j.2]
        · apply xorFin_congr kcGS.free; intro j; dsimp [K, L, z2]
          have hnot : ¬ (kcGST.free + j.1 < kcGST.free) := by omega
          rw [dite_eq_right hnot]
          have hv : kcGST.free + j.1 - kcGST.free = j.1 := by omega
          have heq : (⟨kcGST.free + j.1 - kcGST.free, by omega⟩ : Fin kcGS.free) = j := Fin.ext hv
          rw [heq]
          congr 1; apply xorFin_congr m; intro s; rw [dite_eq_right hnot, heq]
      rw [hsplit_L, hz1_eq, kcGST.kernel_complete _ hrem, vxor_assoc, vxor_self, vxor_zero_right]
    have hfac : kcM.basis = matMulRect K (matMulRect L kcM.basis) := by
      funext r j
      have hMcol : matVecMul (codeContractMat C c) (fun s => kcM.basis s j) = vzero m := by
        funext a; exact congrFun (congrFun kcM.kernel_sound a) j
      have h := hKL_id (fun s => kcM.basis s j) hMcol
      exact (congrFun h r).symm
    have hcb_M : matMulRect kcM.coord kcM.basis = idMat kcM.free := by
      funext i j; dsimp [matMulRect, idMat]
      have h1 : ∀ r : Fin m, (kcM.coord i r && kcM.basis r j) =
          (beqFin (kcM.freeCols i) r && kcM.basis r j) := by
        intro r; rw [kcM.coord_def, beqFin_comm]
      rw [xorFin_congr m h1, xorFin_delta_left, kcM.basis_free_diag]
    have hid_rk : matRank (idMat kcM.free) = kcM.free := by
      have hnull0 : matNullity (idMat kcM.free) = 0 := by
        cases hn : matNullity (idMat kcM.free) with
        | zero => rfl
        | succ _ =>
            rcases exists_nonzero_ker (idMat kcM.free) (by omega) with ⟨x, hx, hne⟩
            rw [matVecMul_id] at hx; exact False.elim (hne hx)
      have hrn := (rank_nullity_rect (idMat kcM.free)).1; omega
    have hle1 : kcM.free ≤ matRank kcM.basis := by
      have h := matRank_mul_le_right kcM.coord kcM.basis
      rw [hcb_M, hid_rk] at h; exact h
    have hle2 : matRank kcM.basis ≤ kcGST.free + kcGS.free := by
      have h1 : matRank kcM.basis = matRank (matTrans kcM.basis) := (matRank_trans _).symm
      have h2 : matTrans (matMulRect K (matMulRect L kcM.basis)) =
          matMulRect (matTrans (matMulRect L kcM.basis)) (matTrans K) := by
        funext j r; dsimp [matTrans, matMulRect]
        exact xorFin_congr (kcGST.free + kcGS.free) (fun s => Bool.and_comm _ _)
      rw [h1, hfac, h2]
      have h3 := matRank_mul_le_right (matTrans (matMulRect L kcM.basis)) (matTrans K)
      have h4 := matRank_le_cols K
      rw [matRank_trans] at h3; omega
    omega
  have hrnM   := (rank_nullity_rect (codeContractMat C c)).1
  have hrnGS  := (rank_nullity_rect GS).1
  have hrnGST := (rank_nullity_rect (matTrans GS)).1
  have htrGS  := matRank_trans GS
  have h1 : kcM.free = matNullity (codeContractMat C c) := rfl
  have h2 : kcGS.free = matNullity GS := rfl
  have h3 : kcGST.free = matNullity (matTrans GS) := rfl
  have h4 : kcZ.free = matNullity (subcodeSuppMat C c) := rfl
  change matRank (codeContractMat C c) + 2 * matNullity (subcodeSuppMat C c) = vweight u
  omega

/-- Saturation Corollary of S4.2 (explaining Golay g_22 and G_24 saturation uniformly):
    If a [2m, m] self-dual code C has minimum distance >= dmin and c != 0 has codeword
    weight w < 2 * dmin, then C[supp(u)] = {0, u} (dim = 1) and rank(T_C(u)) = w - 2! -/
theorem self_dual_contract_rank_saturation {m dmin : Nat} (C : SelfDualCode m)
    (hd : ∀ a : Vec m, a ≠ vzero m → dmin ≤ vweight (rowCombo C.G a))
    (c : Vec m) (hc : c ≠ vzero m) (hlt : vweight (rowCombo C.G c) < 2 * dmin) :
    matRank (codeContractMat C c) + 2 = vweight (rowCombo C.G c) := by
  let Z := subcodeSuppMat C c
  have hZ_c : matVecMul Z c = vzero (2 * m) := by
    funext j; dsimp [Z, matVecMul, subcodeSuppMat, vzero]
    cases hu : rowCombo C.G c j with
    | true =>
        simp only [ite_true, Bool.false_and]
        exact xorFin_false m
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact hu
  have hZ_only : ∀ a : Vec m, matVecMul Z a = vzero (2 * m) → a = vzero m ∨ a = c := by
    intro a ha
    cases hb0 : vbeq a (vzero m) with
    | true => exact Or.inl ((vbeq_true_iff _ _).mp hb0)
    | false =>
        cases hbc : vbeq a c with
        | true => exact Or.inr ((vbeq_true_iff _ _).mp hbc)
        | false =>
            exfalso
            have ha_nz : a ≠ vzero m := (vbeq_false_iff _ _).mp hb0
            have hac_nz : vxor a c ≠ vzero m := by
              intro h0
              apply (vbeq_false_iff _ _).mp hbc
              funext i; have hi := congrFun h0 i; dsimp [vxor, vzero] at hi
              cases h1 : a i <;> cases h2 : c i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
            have hda := hd a ha_nz
            have hdac := hd (vxor a c) hac_nz
            rw [rowCombo_vxor] at hdac
            -- Since supp(rowCombo C.G a) <= supp(rowCombo C.G c), wt(u_a) + wt(u_a ^ u_c) = wt(u_c)!
            have hsub : ∀ j : Fin (2 * m), rowCombo C.G a j = true → rowCombo C.G c j = true := by
              intro j hja
              cases hjc : rowCombo C.G c j with
              | true => rfl
              | false =>
                  have hj := congrFun ha j
                  dsimp [Z, matVecMul, subcodeSuppMat, vzero] at hj
                  rw [hjc] at hj; simp only [Bool.false_eq_true, ite_false] at hj
                  change rowCombo C.G a j = false at hj
                  rw [hja] at hj; cases hj
            have hsum := vweight_vand_add_vxor (rowCombo C.G a) (rowCombo C.G c)
            have hvand : vweight (vand (rowCombo C.G a) (rowCombo C.G c)) = vweight (rowCombo C.G a) := by
              dsimp [vweight]
              apply countFin_congr (2 * m)
              intro j; dsimp [vand]
              cases h1 : rowCombo C.G a j with
              | false => rfl
              | true => rw [hsub j h1]; rfl
            omega
  have hnull_eq1 : matNullity Z = 1 := by
    let kc := rref_kernel_basis Z
    have hge1 : 1 ≤ kc.free := by
      cases hf : kc.free with
      | succ _ => omega
      | zero => exact False.elim (hc (kernel_trivial_of_nullity_zero Z hf c hZ_c))
    have hle1 : kc.free ≤ 1 := by
      cases hf : kc.free with
      | zero => omega
      | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' =>
              exfalso
              let v0 : Vec m := fun r => kc.basis r ⟨0, by omega⟩
              let v1 : Vec m := fun r => kc.basis r ⟨1, by omega⟩
              have hv0_ker : matVecMul Z v0 = vzero (2 * m) := by
                funext j; exact congrFun (congrFun kc.kernel_sound j) ⟨0, by omega⟩
              have hv1_ker : matVecMul Z v1 = vzero (2 * m) := by
                funext j; exact congrFun (congrFun kc.kernel_sound j) ⟨1, by omega⟩
              have hv0_nz : v0 ≠ vzero m := by
                intro h0; have h := congrFun h0 (kc.freeCols ⟨0, by omega⟩)
                dsimp [v0, vzero] at h; rw [kc.basis_free_diag, beqFin_self] at h; cases h
              have hv1_nz : v1 ≠ vzero m := by
                intro h0; have h := congrFun h0 (kc.freeCols ⟨1, by omega⟩)
                dsimp [v1, vzero] at h; rw [kc.basis_free_diag, beqFin_self] at h; cases h
              have hv0_c : v0 = c := (hZ_only v0 hv0_ker).resolve_left hv0_nz
              have hv1_c : v1 = c := (hZ_only v1 hv1_ker).resolve_left hv1_nz
              have heq : v0 = v1 := hv0_c.trans hv1_c.symm
              have h := congrFun heq (kc.freeCols ⟨0, by omega⟩)
              dsimp [v0, v1] at h
              rw [kc.basis_free_diag, kc.basis_free_diag, beqFin_self] at h
              have hne : (⟨0, by omega⟩ : Fin kc.free) ≠ ⟨1, by omega⟩ := by
                intro e; have hv := congrArg Fin.val e; dsimp only at hv; omega
              rw [(beqFin_false_iff _ _).mpr hne] at h; cases h
    change kc.free = 1; omega
  have hform := self_dual_contract_rank_formula C c
  rw [hnull_eq1] at hform
  omega

/-! ### 5. Mod-4 Parity Dichotomy & Pure-Integer MacWilliams n = 6, 7 Obstructions -/

/-- For any two orthogonal vectors over F_2 (vdot u v = false),
    wt(u ^ v) = wt(u) + wt(v) (mod 4). -/
theorem vweight_vxor_mod4_of_orth {t : Nat} (u v : Vec t) (horth : vdot u v = false) :
    vweight (vxor u v) % 4 = (vweight u + vweight v) % 4 := by
  have heq := vweight_vand_add_vxor u v
  have hvand_even : vweight (vand u v) % 2 = 0 := by
    dsimp [vdot] at horth
    rw [xorFin_eq_countFin_mod2] at horth
    change Nat.beq (vweight (vand u v) % 2) 1 = false at horth
    cases hm : vweight (vand u v) % 2 with
    | zero => rfl
    | succ r =>
        have hr : r = 0 := by omega
        subst hr; rw [hm] at horth; cases horth
  omega

/-- Mod-4 Parity Dichotomy on ANY self-orthogonal binary linear code Y : Mat t n:
    the number of codewords of weight == 2 (mod 4) is EITHER 0 (doubly-even)
    OR 2^(n - 1) (singly-even). -/
theorem mod4_parity_dichotomy {t n : Nat} (hn : 1 ≤ n) (Y : Mat t n)
    (hso : ∀ a b : Vec n, vdot (matVecMul Y a) (matVecMul Y b) = false) :
    let P : Vec n → Bool := fun c => Nat.beq (vweight (matVecMul Y c) % 4) 2
    countVecBool n P = 0 ∨ countVecBool n P = 2 ^ (n - 1) := by
  intro P
  have heven_all : ∀ c : Vec n, vweight (matVecMul Y c) % 2 = 0 := by
    intro c
    have h := hso c c
    rw [vdot_self, xorFin_eq_countFin_mod2] at h
    change Nat.beq (vweight (matVecMul Y c) % 2) 1 = false at h
    cases hm : vweight (matVecMul Y c) % 2 with
    | zero => rfl
    | succ r =>
        have hr : r = 0 := by omega
        subst hr; rw [hm] at h; cases h
  have hlin : ∀ c1 c2 : Vec n, P (vxor c1 c2) = xor (P c1) (P c2) := by
    intro c1 c2
    dsimp [P]
    rw [matVecMul_vxor, vweight_vxor_mod4_of_orth _ _ (hso c1 c2)]
    have he1 := heven_all c1
    have he2 := heven_all c2
    have h1 : vweight (matVecMul Y c1) % 4 = 0 ∨ vweight (matVecMul Y c1) % 4 = 2 := by omega
    have h2 : vweight (matVecMul Y c2) % 4 = 0 ∨ vweight (matVecMul Y c2) % 4 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hs : (vweight (matVecMul Y c1) + vweight (matVecMul Y c2)) % 4 = 0 := by omega
      rw [h1, h2, hs]; rfl
    · have hs : (vweight (matVecMul Y c1) + vweight (matVecMul Y c2)) % 4 = 2 := by omega
      rw [h1, h2, hs]; rfl
    · have hs : (vweight (matVecMul Y c1) + vweight (matVecMul Y c2)) % 4 = 2 := by omega
      rw [h1, h2, hs]; rfl
    · have hs : (vweight (matVecMul Y c1) + vweight (matVecMul Y c2)) % 4 = 0 := by omega
      rw [h1, h2, hs]; rfl
  cases hf : existsVec n P with
  | none =>
      left
      have hall0 := existsVec_none n P hf
      rw [countVecBool_congr n hall0, countVecBool_false]
  | some u =>
      right
      have hu : P u = true := existsVec_some n P u hf
      have hshift := countVecBool_xor_shift n u P
      have hflip : countVecBool n (fun v => P (vxor v u)) = countVecBool n (fun v => !(P v)) := by
        apply countVecBool_congr n
        intro v; rw [hlin v u, hu]; cases P v <;> rfl
      have htot := countVecBool_add_not n P
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have heq : n = (n - 1) + 1 := by omega
        conv => lhs; rw [heq]
        rw [Nat.pow_succ]; omega
      omega

/-- Exact MacWilliams K_1 = 0 identity on any reduced binary code (all rows Y_j nonzero). -/
theorem code_krawtchouk_k1_zero {t n : Nat} (Y : Mat t n)
    (hnz : ∀ j : Fin t, Y j ≠ vzero n) :
    sumVecInt n (fun c => (t : Int) - 2 * (vweight (matVecMul Y c) : Int)) = 0 := by
  have hswap : ∀ (m : Nat) (M : Mat m n), (∀ j : Fin m, M j ≠ vzero n) →
      sumVecInt n (fun c => (m : Int) - 2 * (vweight (matVecMul M c) : Int)) = 0 := by
    intro m
    induction m with
    | zero =>
        intro M _
        have hz : ∀ c : Vec n, ((0 : Nat) : Int) - 2 * (vweight (matVecMul M c) : Int) = 0 := by
          intro c; rfl
        rw [sumVecInt_congr n hz]
        have h0 : ∀ s : Nat, sumVecInt s (fun _ => (0 : Int)) = 0 := by
          intro s; induction s with | zero => rfl | succ s ih' => dsimp [sumVecInt]; rw [ih']; rfl
        exact h0 n
    | succ m ih =>
        intro M hM
        let Mlo : Mat m n := fun j => M ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        have hsplit : ∀ c : Vec n,
            ((m + 1 : Nat) : Int) - 2 * (vweight (matVecMul M c) : Int) =
            ((m : Int) - 2 * (vweight (matVecMul Mlo c) : Int)) +
            (if vdot (M ⟨m, Nat.lt_succ_self m⟩) c then (-1 : Int) else 1) := by
          intro c
          dsimp [vweight, countFin]
          have hlo_eq : countFin m (fun i => matVecMul M c ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
              countFin m (matVecMul Mlo c) := rfl
          have htop : matVecMul M c ⟨m, Nat.lt_succ_self m⟩ = vdot (M ⟨m, Nat.lt_succ_self m⟩) c := rfl
          rw [hlo_eq, htop]
          cases vdot (M ⟨m, Nat.lt_succ_self m⟩) c <;> dsimp [cond] <;> omega
        rw [sumVecInt_congr n hsplit, sumVecInt_add n,
            ih Mlo (fun j => hM ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
            sumVecInt_char_nonzero n (M ⟨m, Nat.lt_succ_self m⟩) (hM ⟨m, Nat.lt_succ_self m⟩)]
        rfl
  exact hswap t Y hnz

/-- Complete Pure-Integer MacWilliams Theorem at n = 6, t = 13 (A2-3, with A_12 included!):
    Every [13, 6, >= 4] self-orthogonal code (A_0 = 1, A_2 = 0, B_0 = 1, B_1 = A_12,
    B_2 = 0, B_3 = A_10) satisfies A_4 = 10 + 5 * A_12, A_6 = 28 + 4 * A_12,
    A_8 = 21 - 6 * A_12, A_10 = 4 - 4 * A_12, and hence ALWAYS 10 <= A_4! -/
theorem macwilliams_n6_a4_ge_10 (A4 A6 A8 A10 A12 : Nat)
    (hK0 : 1 + A4 + A6 + A8 + A10 + A12 = 64)
    (hK1 : (13 : Int) + 5 * A4 + A6 - 3 * A8 - 7 * A10 - 11 * A12 = 64 * A12)
    (hK2 : (78 : Int) + 6 * A4 - 6 * A6 - 2 * A8 + 18 * A10 + 54 * A12 = 0)
    (hK3 : (286 : Int) - 10 * A4 - 6 * A6 + 14 * A8 - 14 * A10 - 154 * A12 = 64 * A10) :
    A4 = 10 + 5 * A12 ∧ A6 = 28 + 4 * A12 ∧ A8 = 21 - 6 * A12 ∧ A10 = 4 - 4 * A12 ∧ 10 ≤ A4 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Specialization of macwilliams_n6_a4_ge_10 to projective (A_12 = 0) punctured [14, 7, >= 4] codes. -/
theorem macwilliams_n6_a4_eq_10 (A4 A6 A8 A10 : Nat)
    (hK0 : 1 + A4 + A6 + A8 + A10 = 64)
    (hK1 : (13 : Int) + 5 * A4 + A6 - 3 * A8 - 7 * A10 = 0)
    (hK2 : (78 : Int) + 6 * A4 - 6 * A6 - 2 * A8 + 18 * A10 = 0)
    (hmod4 : A6 + A10 = 0 ∨ A6 + A10 = 32) :
    A4 = 10 ∧ A6 = 28 ∧ A8 = 21 ∧ A10 = 4 := by
  rcases hmod4 with h0 | h32
  · exact False.elim (by omega)
  · exact ⟨by omega, by omega, by omega, by omega⟩

/-- Complete Pure-Integer MacWilliams + Mod-4 Parity Dichotomy Theorem at n = 7, t = 15 (A2-3, with A_14 included!):
    Every [15, 7, >= 4] self-orthogonal code (A_0 = 1, A_2 = 0, B_0 = 1, B_1 = A_14,
    B_2 = 0, B_3 = A_12, and Mod-4 dichotomy A_6 + A_10 + A_14 in {0, 64}) satisfies
    A_4 = 3 * A_12 + 14 * A_14, A_8 = 15 + 12 * A_12 + 34 * A_14, A_12 + 3 * A_14 in {3, 7},
    and hence ALWAYS 9 <= A_4! -/
theorem macwilliams_n7_a4_ge_9 (A4 A6 A8 A10 A12 A14 : Nat)
    (hK0 : 1 + A4 + A6 + A8 + A10 + A12 + A14 = 128)
    (hK1 : (15 : Int) + 7 * A4 + 3 * A6 - A8 - 5 * A10 - 9 * A12 - 13 * A14 = 128 * A14)
    (hK2 : (105 : Int) + 17 * A4 - 3 * A6 - 7 * A8 + 5 * A10 + 33 * A12 + 77 * A14 = 0)
    (hK3 : (455 : Int) + 7 * A4 - 17 * A6 + 7 * A8 + 15 * A10 - 57 * A12 - 273 * A14 = 128 * A12)
    (hmod4 : A6 + A10 + A14 = 0 ∨ A6 + A10 + A14 = 64) :
    A4 = 3 * A12 + 14 * A14 ∧
    A8 = 15 + 12 * A12 + 34 * A14 ∧
    (A12 + 3 * A14 = 3 ∨ A12 + 3 * A14 = 7) ∧
    9 ≤ A4 := by
  rcases hmod4 with h0 | h64
  · exact ⟨by omega, by omega, Or.inr (by omega), by omega⟩
  · exact ⟨by omega, by omega, Or.inl (by omega), by omega⟩

end SeamIsotropy
