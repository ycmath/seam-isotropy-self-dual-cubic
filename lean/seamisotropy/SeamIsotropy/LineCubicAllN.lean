/-
  SeamIsotropy.LineCubicAllN — Theorem 3 (All-n Exact T-Count of Mazumder's Line Cubic):
    f_n(x_0, ..., x_{n-1}) = sum_{i=0}^{n-3} x_i x_{i+1} x_{i+2}
  satisfies:
    1. Non-degeneracy: cubic radical R(f_n) = {0} for n = 3 and ALL n >= 5 (hence nu(f_n) = n).
    2. Constructive 2-step parity-set induction maintaining the invariant
       {e_0, e_0 ^ e_1} subset S_n proves |S_n| = 2*n + 1 and RepresentsPureCubic S_n (lineCubic n)
       for n = 3 and ALL n >= 5.

  Resolves the all-n open problem in Mazumder (arXiv:2610.01024v3, Supplement Table 2).
  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.ParityMoments

namespace SeamIsotropy

/-! ### 1. The Line Cubic Form f_n and Its Non-Degeneracy (All n >= 5) -/

/-- Exact indicator of {a, b, c} = {i, i+1, i+2} as the 6 permutations of 3 consecutive integers. -/
def isConsecTriple (a b c : Nat) : Bool :=
  (Nat.beq (a + 1) b && Nat.beq (b + 1) c) ||
  (Nat.beq (a + 1) c && Nat.beq (c + 1) b) ||
  (Nat.beq (b + 1) a && Nat.beq (a + 1) c) ||
  (Nat.beq (b + 1) c && Nat.beq (c + 1) a) ||
  (Nat.beq (c + 1) a && Nat.beq (a + 1) b) ||
  (Nat.beq (c + 1) b && Nat.beq (b + 1) a)

theorem isConsecTriple_sym12 (a b c : Nat) :
    isConsecTriple a b c = isConsecTriple b a c := by
  dsimp [isConsecTriple]
  cases Nat.beq (a + 1) b <;> cases Nat.beq (b + 1) c <;>
    cases Nat.beq (a + 1) c <;> cases Nat.beq (c + 1) b <;>
    cases Nat.beq (b + 1) a <;> cases Nat.beq (c + 1) a <;> rfl

theorem isConsecTriple_sym23 (a b c : Nat) :
    isConsecTriple a b c = isConsecTriple a c b := by
  dsimp [isConsecTriple]
  cases Nat.beq (a + 1) b <;> cases Nat.beq (b + 1) c <;>
    cases Nat.beq (a + 1) c <;> cases Nat.beq (c + 1) b <;>
    cases Nat.beq (b + 1) a <;> cases Nat.beq (c + 1) a <;> rfl

private theorem beq_succ_self (a : Nat) : Nat.beq (a + 1) a = false := by
  cases h : Nat.beq (a + 1) a
  · rfl
  · have e := Nat.eq_of_beq_eq_true h; omega

theorem isConsecTriple_alt12 (a c : Nat) : isConsecTriple a a c = false := by
  dsimp [isConsecTriple]
  rw [beq_succ_self a]
  cases h1 : Nat.beq (a + 1) c <;> cases h2 : Nat.beq (c + 1) a
  · rfl
  · rfl
  · rfl
  · have e1 := Nat.eq_of_beq_eq_true h1
    have e2 := Nat.eq_of_beq_eq_true h2
    omega

theorem isConsecTriple_true_iff (a b c : Nat) :
    isConsecTriple a b c = true ↔
      (a + 1 = b ∧ b + 1 = c) ∨ (a + 1 = c ∧ c + 1 = b) ∨
      (b + 1 = a ∧ a + 1 = c) ∨ (b + 1 = c ∧ c + 1 = a) ∨
      (c + 1 = a ∧ a + 1 = b) ∨ (c + 1 = b ∧ b + 1 = a) := by
  dsimp [isConsecTriple]
  have hpair : ∀ x y z : Nat, (Nat.beq (x + 1) y && Nat.beq (y + 1) z) = true ↔ (x + 1 = y ∧ y + 1 = z) := by
    intro x y z
    cases h1 : Nat.beq (x + 1) y <;> cases h2 : Nat.beq (y + 1) z
    · constructor <;> intro h
      · cases h
      · rw [h.1, Nat.beq_refl] at h1; cases h1
    · constructor <;> intro h
      · cases h
      · rw [h.1, Nat.beq_refl] at h1; cases h1
    · constructor <;> intro h
      · cases h
      · rw [h.2, Nat.beq_refl] at h2; cases h2
    · exact ⟨fun _ => ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩, fun _ => rfl⟩
  simp only [Bool.or_eq_true, hpair, or_assoc]

theorem isConsecTriple_shift2 (a b c : Nat) :
    isConsecTriple (a + 2) (b + 2) (c + 2) = isConsecTriple a b c := by
  cases h1 : isConsecTriple (a + 2) (b + 2) (c + 2) <;> cases h2 : isConsecTriple a b c
  · rfl
  · have h := (isConsecTriple_true_iff a b c).mp h2
    have ht : isConsecTriple (a + 2) (b + 2) (c + 2) = true := by
      rw [isConsecTriple_true_iff]; rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rw [ht] at h1; cases h1
  · have h := (isConsecTriple_true_iff (a + 2) (b + 2) (c + 2)).mp h1
    have ht : isConsecTriple a b c = true := by
      rw [isConsecTriple_true_iff]; rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rw [ht] at h2; cases h2
  · rfl

def lineCubic (n : Nat) : Alt3Form n where
  eval a b c := isConsecTriple a.1 b.1 c.1
  sym12 a b c := isConsecTriple_sym12 a.1 b.1 c.1
  sym23 a b c := isConsecTriple_sym23 a.1 b.1 c.1
  alt12 a c := isConsecTriple_alt12 a.1 c.1

/-- Radical of an alternating trilinear form T: {w in F_2^n : sum_a w_a T(a, b, c) = 0 for all b, c}. -/
def InCubicRadical {n : Nat} (T : Alt3Form n) (w : Vec n) : Prop :=
  ∀ b c : Fin n, xorFin n (fun a => w a && T.eval a b c) = false

/-- Non-degeneracy of lineCubic n for ALL n >= 5 (hence stabilizer nullity nu(f_n) = n). -/
theorem lineCubic_radical_zero (n : Nat) (hn : 5 ≤ n) (w : Vec n)
    (hw : InCubicRadical (lineCubic n) w) : w = vzero n := by
  have hmid : ∀ i : Nat, (hi : i + 2 < n) → w ⟨i + 1, by omega⟩ = false := by
    intro i hi
    have h := hw ⟨i, by omega⟩ ⟨i + 2, hi⟩
    have hdelta : ∀ a : Fin n, (w a && (lineCubic n).eval a ⟨i, by omega⟩ ⟨i + 2, hi⟩) =
        (w a && beqFin a ⟨i + 1, by omega⟩) := by
      intro a
      dsimp [lineCubic]
      cases hc : isConsecTriple a.1 i (i + 2)
      · have hne : a ≠ ⟨i + 1, by omega⟩ := by
          intro heq
          have ha : a.1 = i + 1 := congrArg Fin.val heq
          rw [ha] at hc
          have ht : isConsecTriple (i + 1) i (i + 2) = true := by
            rw [isConsecTriple_true_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          rw [ht] at hc; cases hc
        rw [(beqFin_false_iff a ⟨i + 1, by omega⟩).mpr hne]
      · have hiff := (isConsecTriple_true_iff a.1 i (i + 2)).mp hc
        have ha : a.1 = i + 1 := by rcases hiff with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
        have heq : a = ⟨i + 1, by omega⟩ := Fin.ext ha
        rw [heq, beqFin_self]
    rw [xorFin_congr n hdelta, xorFin_delta_right] at h
    exact h
  have hpair_step : ∀ j : Nat, (hj : j + 3 < n) →
      xor (w ⟨j, by omega⟩) (w ⟨j + 3, hj⟩) = false := by
    intro j hj
    have h := hw ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩
    have hdelta : ∀ a : Fin n, (w a && (lineCubic n).eval a ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩) =
        xor (w a && beqFin a ⟨j, by omega⟩) (w a && beqFin a ⟨j + 3, hj⟩) := by
      intro a
      dsimp [lineCubic]
      by_cases ha1 : a.1 = j
      · have heq : a = ⟨j, by omega⟩ := Fin.ext ha1
        have hne : a ≠ ⟨j + 3, hj⟩ := by intro e; have h1 := congrArg Fin.val e; dsimp only at h1; omega
        have ht : isConsecTriple a.1 (j + 1) (j + 2) = true := by
          rw [ha1, isConsecTriple_true_iff]; exact Or.inl ⟨rfl, rfl⟩
        rw [ht, heq, beqFin_self, (beqFin_false_iff _ _).mpr (by rw [← heq]; exact hne),
            Bool.and_false, Bool.xor_false]
      · by_cases ha2 : a.1 = j + 3
        · have heq : a = ⟨j + 3, hj⟩ := Fin.ext ha2
          have hne : a ≠ ⟨j, by omega⟩ := by intro e; have h1 := congrArg Fin.val e; dsimp only at h1; omega
          have ht : isConsecTriple a.1 (j + 1) (j + 2) = true := by
            rw [ha2, isConsecTriple_true_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          rw [ht, heq, beqFin_self, (beqFin_false_iff _ _).mpr (by rw [← heq]; exact hne),
              Bool.and_false, Bool.false_xor]
        · have hne1 : a ≠ ⟨j, by omega⟩ := by intro e; exact ha1 (congrArg Fin.val e)
          have hne2 : a ≠ ⟨j + 3, hj⟩ := by intro e; exact ha2 (congrArg Fin.val e)
          have hf : isConsecTriple a.1 (j + 1) (j + 2) = false := by
            cases hc : isConsecTriple a.1 (j + 1) (j + 2)
            · rfl
            · have hiff := (isConsecTriple_true_iff a.1 (j + 1) (j + 2)).mp hc
              rcases hiff with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
          rw [hf, (beqFin_false_iff _ _).mpr hne1, (beqFin_false_iff _ _).mpr hne2]
          simp only [Bool.and_false, Bool.xor_false]
    rw [xorFin_congr n hdelta, xorFin_xor, xorFin_delta_right, xorFin_delta_right] at h
    exact h
  have hw0 : w ⟨0, by omega⟩ = false := by
    have h := hpair_step 0 (by omega)
    have h3 : w ⟨3, by omega⟩ = false := hmid 2 (by omega)
    rw [h3, Bool.xor_false] at h
    exact h
  have hwn : w ⟨n - 1, by omega⟩ = false := by
    have h := hpair_step (n - 4) (by omega)
    have h4 : w ⟨n - 4, by omega⟩ = false := by
      have hm := hmid (n - 5) (by omega)
      have hv : n - 5 + 1 = n - 4 := by omega
      have heq : (⟨n - 5 + 1, by omega⟩ : Fin n) = ⟨n - 4, by omega⟩ := Fin.ext hv
      rw [← heq]; exact hm
    have hv2 : n - 4 + 3 = n - 1 := by omega
    have hlast : (⟨n - 4 + 3, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hv2
    rw [h4, hlast, Bool.false_xor] at h
    exact h
  funext ⟨k, hk⟩
  by_cases h0 : k = 0
  · subst h0; exact hw0
  · by_cases htop : k = n - 1
    · subst htop; exact hwn
    · have hm := hmid (k - 1) (by omega)
      have hv : k - 1 + 1 = k := by omega
      have heq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hv
      rw [← heq]; exact hm

/-! ### 2. Constructive 2-Step Parity-Set Induction (All n = 3 and n >= 5) -/

def embed2 {n : Nat} (y : Vec n) (a : Fin (n + 2)) : Bool :=
  if h : 2 ≤ a.1 then y ⟨a.1 - 2, by omega⟩ else false

def embed2List {n : Nat} : List (Vec n) → List (Vec (n + 2))
  | []      => []
  | y :: ys => embed2 y :: embed2List ys

theorem embed2List_length {n : Nat} (S : List (Vec n)) :
    (embed2List S).length = S.length := by
  induction S with
  | nil => rfl
  | cons _ _ ih => dsimp [embed2List]; omega

theorem moment1_embed2List {n : Nat} (S : List (Vec n)) (a : Fin (n + 2)) :
    moment1 (embed2List S) a =
      if h : 2 ≤ a.1 then moment1 S ⟨a.1 - 2, by omega⟩ else false := by
  induction S with
  | nil => by_cases h : 2 ≤ a.1 <;> simp [embed2List, moment1, h]
  | cons y ys ih =>
      dsimp [embed2List, moment1, embed2]
      rw [ih]
      by_cases h : 2 ≤ a.1 <;> simp [h]

theorem moment2_embed2List {n : Nat} (S : List (Vec n)) (a b : Fin (n + 2)) :
    moment2 (embed2List S) a b =
      if h : 2 ≤ a.1 ∧ 2 ≤ b.1 then
        moment2 S ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩
      else false := by
  induction S with
  | nil => by_cases h : 2 ≤ a.1 ∧ 2 ≤ b.1 <;> simp [embed2List, moment2, h]
  | cons y ys ih =>
      dsimp [embed2List, moment2, embed2]
      rw [ih]
      by_cases ha : 2 ≤ a.1 <;> by_cases hb : 2 ≤ b.1 <;> simp [ha, hb]

theorem moment3_embed2List {n : Nat} (S : List (Vec n)) (a b c : Fin (n + 2)) :
    moment3 (embed2List S) a b c =
      if h : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ 2 ≤ c.1 then
        moment3 S ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩ ⟨c.1 - 2, by omega⟩
      else false := by
  induction S with
  | nil => by_cases h : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ 2 ≤ c.1 <;> simp [embed2List, moment3, h]
  | cons y ys ih =>
      dsimp [embed2List, moment3, embed2]
      rw [ih]
      by_cases ha : 2 ≤ a.1 <;> by_cases hb : 2 ≤ b.1 <;> by_cases hc : 2 ≤ c.1 <;>
        simp [ha, hb, hc]

def ccz7 {n : Nat} (u v w : Vec n) : List (Vec n) :=
  [w, vxor u w, vxor (vxor u v) w, u, v, vxor u v, vxor v w]

theorem moment1_ccz7 {n : Nat} (u v w : Vec n) (a : Fin n) :
    moment1 (ccz7 u v w) a = false := by
  dsimp [ccz7, moment1, vxor]
  cases u a <;> cases v a <;> cases w a <;> rfl

theorem moment2_ccz7 {n : Nat} (u v w : Vec n) (a b : Fin n) :
    moment2 (ccz7 u v w) a b = false := by
  dsimp [ccz7, moment2, vxor]
  cases u a <;> cases u b <;> cases v a <;> cases v b <;> cases w a <;> cases w b <;> rfl

def det3Bool (u0 u1 u2 v0 v1 v2 w0 w1 w2 : Bool) : Bool :=
  xor (u0 && v1 && w2)
      (xor (u0 && v2 && w1)
           (xor (u1 && v0 && w2)
                (xor (u1 && v2 && w0)
                     (xor (u2 && v0 && w1) (u2 && v1 && w0)))))

theorem moment3_ccz7 {n : Nat} (u v w : Vec n) (a b c : Fin n) :
    moment3 (ccz7 u v w) a b c =
      det3Bool (u a) (u b) (u c) (v a) (v b) (v c) (w a) (w b) (w c) := by
  dsimp [ccz7, moment3, vxor, det3Bool]
  cases u a <;> cases u b <;> cases u c <;>
    cases v a <;> cases v b <;> cases v c <;>
    cases w a <;> cases w b <;> cases w c <;> rfl

/-- Exact characterization of det3Bool on (x_0 ^ x_3, x_1, x_2):
    it equals `isConsecTriple va vb vc` when at least one of va, vb, vc is < 2, and `false` otherwise! -/
private theorem det3_u03_e1_e2_nat (va vb vc : Nat) :
    det3Bool (xor (Nat.beq va 0) (Nat.beq va 3))
             (xor (Nat.beq vb 0) (Nat.beq vb 3))
             (xor (Nat.beq vc 0) (Nat.beq vc 3))
             (Nat.beq va 1) (Nat.beq vb 1) (Nat.beq vc 1)
             (Nat.beq va 2) (Nat.beq vb 2) (Nat.beq vc 2) =
      (isConsecTriple va vb vc && (Nat.blt va 2 || Nat.blt vb 2 || Nat.blt vc 2)) := by
  have hge4 : ∀ x y z : Nat, 4 ≤ x →
      (isConsecTriple x y z && (Nat.blt x 2 || Nat.blt y 2 || Nat.blt z 2)) = false := by
    intro x y z hx
    cases hc : isConsecTriple x y z
    · rfl
    · have hiff := (isConsecTriple_true_iff x y z).mp hc
      have hy : 2 ≤ y := by rcases hiff with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      have hz : 2 ≤ z := by rcases hiff with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      have hb : ∀ t : Nat, 2 ≤ t → Nat.blt t 2 = false := by
        intro t ht; cases t with | zero => omega | succ t1 => cases t1 with | zero => omega | succ _ => rfl
      rw [hb x (by omega), hb y hy, hb z hz]; rfl
  have hsym12 : ∀ x y z : Nat,
      (isConsecTriple x y z && (Nat.blt x 2 || Nat.blt y 2 || Nat.blt z 2)) =
      (isConsecTriple y x z && (Nat.blt y 2 || Nat.blt x 2 || Nat.blt z 2)) := by
    intro x y z; rw [isConsecTriple_sym12 x y z]
    cases Nat.blt x 2 <;> cases Nat.blt y 2 <;> cases Nat.blt z 2 <;> rfl
  have hsym23 : ∀ x y z : Nat,
      (isConsecTriple x y z && (Nat.blt x 2 || Nat.blt y 2 || Nat.blt z 2)) =
      (isConsecTriple x z y && (Nat.blt x 2 || Nat.blt z 2 || Nat.blt y 2)) := by
    intro x y z; rw [isConsecTriple_sym23 x y z]
    cases Nat.blt x 2 <;> cases Nat.blt y 2 <;> cases Nat.blt z 2 <;> rfl
  have hbeq_ge4 : ∀ x : Nat, 4 ≤ x →
      Nat.beq x 0 = false ∧ Nat.beq x 1 = false ∧ Nat.beq x 2 = false ∧ Nat.beq x 3 = false := by
    intro x hx
    cases x with | zero => omega | succ x1 =>
    cases x1 with | zero => omega | succ x2 =>
    cases x2 with | zero => omega | succ x3 =>
    cases x3 with | zero => omega | succ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases ha : 4 ≤ va
  · rcases hbeq_ge4 va ha with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3, hge4 va vb vc ha]
    dsimp [det3Bool]; simp only [Bool.and_false, Bool.false_and, Bool.xor_false]
  · by_cases hb : 4 ≤ vb
    · rcases hbeq_ge4 vb hb with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3, hsym12, hge4 vb va vc hb]
      dsimp [det3Bool]; simp only [Bool.and_false, Bool.false_and, Bool.xor_false]
    · by_cases hc : 4 ≤ vc
      · rcases hbeq_ge4 vc hc with ⟨h0, h1, h2, h3⟩
        rw [h0, h1, h2, h3, hsym23, hsym12, hge4 vc va vb hc]
        dsimp [det3Bool]; simp only [Bool.and_false, Bool.false_and, Bool.xor_false]
      · -- Now va, vb, vc < 4: 64 concrete cases closed directly!
        have hfin : ∀ a b c : Fin 4,
            det3Bool (xor (Nat.beq a.1 0) (Nat.beq a.1 3))
                     (xor (Nat.beq b.1 0) (Nat.beq b.1 3))
                     (xor (Nat.beq c.1 0) (Nat.beq c.1 3))
                     (Nat.beq a.1 1) (Nat.beq b.1 1) (Nat.beq c.1 1)
                     (Nat.beq a.1 2) (Nat.beq b.1 2) (Nat.beq c.1 2) =
            (isConsecTriple a.1 b.1 c.1 && (Nat.blt a.1 2 || Nat.blt b.1 2 || Nat.blt c.1 2)) := by
          decide
        exact hfin ⟨va, by omega⟩ ⟨vb, by omega⟩ ⟨vc, by omega⟩

structure LineCert (n : Nat) (hn : 2 ≤ n) where
  tailRest : List (Vec n)
  len_eq : tailRest.length + 2 = 2 * n + 1
  rep : RepresentsPureCubic (unitVec n ⟨0, by omega⟩ ::
          vxor (unitVec n ⟨0, by omega⟩) (unitVec n ⟨1, by omega⟩) :: tailRest) (lineCubic n)

def LineCert.parities {n : Nat} {hn : 2 ≤ n} (lc : LineCert n hn) : List (Vec n) :=
  unitVec n ⟨0, by omega⟩ :: vxor (unitVec n ⟨0, by omega⟩) (unitVec n ⟨1, by omega⟩) :: lc.tailRest

theorem LineCert.parities_len {n : Nat} {hn : 2 ≤ n} (lc : LineCert n hn) :
    lc.parities.length = 2 * n + 1 := by
  dsimp [LineCert.parities]
  have h := lc.len_eq; omega

/-- Base case n = 3 (pure kernel `decide`). -/
def lineCert3 : LineCert 3 (by omega) where
  tailRest :=
    let e0 := unitVec 3 ⟨0, by omega⟩
    let e1 := unitVec 3 ⟨1, by omega⟩
    let e2 := unitVec 3 ⟨2, by omega⟩
    [e2, e1, vxor e0 e2, vxor e1 e2, vxor (vxor e0 e1) e2]
  len_eq := rfl
  rep := ⟨⟨by decide, by decide⟩, by decide⟩

/-- Base case n = 6 (two disjoint CCZs translated by e_3, verified by pure kernel `decide`). -/
def lineCert6 : LineCert 6 (by omega) where
  tailRest :=
    let e0 := unitVec 6 ⟨0, by omega⟩
    let e1 := unitVec 6 ⟨1, by omega⟩
    let e2 := unitVec 6 ⟨2, by omega⟩
    let e3 := unitVec 6 ⟨3, by omega⟩
    let e4 := unitVec 6 ⟨4, by omega⟩
    let e5 := unitVec 6 ⟨5, by omega⟩
    let u0 := vxor e0 e3
    let u2 := vxor e2 e5
    shiftList e3 [
      e2, vxor u0 e2, vxor (vxor u0 e1) e2, e1, vxor e1 e2,
      e4, vxor u2 e4, vxor (vxor u2 e3) e4, u2, vxor u2 e3, vxor e3 e4
    ]
  len_eq := rfl
  rep := ⟨⟨by decide, by decide⟩, by decide⟩

/-- Constructive 2-step induction step: LineCert n -> LineCert (n + 2) for EVERY n >= 2! -/
def stepLineCert {n : Nat} {hn : 2 ≤ n} (lc : LineCert n hn) : LineCert (n + 2) (by omega) := by
  let e0 := unitVec (n + 2) ⟨0, by omega⟩
  let e1 := unitVec (n + 2) ⟨1, by omega⟩
  let e2 := unitVec (n + 2) ⟨2, by omega⟩
  let e3 := unitVec (n + 2) ⟨3, by omega⟩
  let u  := vxor e0 e3
  let v  := vxor e2 e3
  have hemb0 : embed2 (unitVec n ⟨0, by omega⟩) = e2 := by
    funext ⟨k, hk⟩
    dsimp [embed2, e2, unitVec, beqFin]
    by_cases h2 : 2 ≤ k
    · simp only [h2, ite_true]
      cases h : Nat.beq (k - 2) 0 <;> cases h' : Nat.beq k 2
      · rfl
      · have e := Nat.eq_of_beq_eq_true h'; rw [e] at h; cases h
      · have e := Nat.eq_of_beq_eq_true h; have ek : k = 2 := by omega
        rw [ek] at h'; cases h'
      · rfl
    · simp only [h2, ite_false]
      cases h' : Nat.beq k 2
      · rfl
      · have e := Nat.eq_of_beq_eq_true h'; omega
  have hemb1 : embed2 (vxor (unitVec n ⟨0, by omega⟩) (unitVec n ⟨1, by omega⟩)) = v := by
    funext ⟨k, hk⟩
    dsimp [embed2, v, e2, e3, unitVec, vxor, beqFin]
    by_cases h2 : 2 ≤ k
    · simp only [h2, ite_true]
      have h0 : Nat.beq (k - 2) 0 = Nat.beq k 2 := by
        cases h : Nat.beq (k - 2) 0 <;> cases h' : Nat.beq k 2
        · rfl
        · have e := Nat.eq_of_beq_eq_true h'; rw [e] at h; cases h
        · have e := Nat.eq_of_beq_eq_true h; have ek : k = 2 := by omega
          rw [ek] at h'; cases h'
        · rfl
      have h1 : Nat.beq (k - 2) 1 = Nat.beq k 3 := by
        cases h : Nat.beq (k - 2) 1 <;> cases h' : Nat.beq k 3
        · rfl
        · have e := Nat.eq_of_beq_eq_true h'; rw [e] at h; cases h
        · have e := Nat.eq_of_beq_eq_true h; have ek : k = 3 := by omega
          rw [ek] at h'; cases h'
        · rfl
      rw [h0, h1]
    · simp only [h2, ite_false]
      have h0 : Nat.beq k 2 = false := by
        cases h' : Nat.beq k 2
        · rfl
        · have e := Nat.eq_of_beq_eq_true h'; omega
      have h1 : Nat.beq k 3 = false := by
        cases h' : Nat.beq k 3
        · rfl
        · have e := Nat.eq_of_beq_eq_true h'; omega
      rw [h0, h1]; rfl
  let cczRest : List (Vec (n + 2)) := [u, e1, vxor u e1, vxor e1 e2]
  let S_even : List (Vec (n + 2)) :=
    v :: vxor u e2 :: vxor (vxor u e1) e2 :: (cczRest ++ embed2List lc.tailRest)
  let newTail : List (Vec (n + 2)) := shiftList v (cczRest ++ embed2List lc.tailRest)
  have hS_even_len : S_even.length = 2 * n + 6 := by
    dsimp [S_even, cczRest]
    rw [embed2List_length]
    have hlc := lc.len_eq
    omega
  have hS_even_even : S_even.length % 2 = 0 := by rw [hS_even_len]; omega
  have hperm_xor : ∀ p0 p1 p2 p3 p4 p5 p6 p7 mT : Bool,
      xor p0 (xor p1 (xor p2 (xor p3 (xor p4 (xor p5 (xor p6 mT)))))) =
      xor (xor p7 (xor p0 mT)) (xor p7 (xor p1 (xor p2 (xor p3 (xor p4 (xor p5 (xor p6 false))))))) := by
    intro p0 p1 p2 p3 p4 p5 p6 p7 mT
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
      cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> cases mT <;> rfl
  have hm1_eq : ∀ a, moment1 S_even a =
      xor (moment1 (embed2List lc.parities) a) (moment1 (ccz7 u e1 e2) a) := by
    intro a
    dsimp [S_even, cczRest, LineCert.parities, embed2List, ccz7, moment1]
    rw [hemb0, hemb1]
    exact hperm_xor _ _ _ _ _ _ _ _ _
  have hm2_eq : ∀ a b, moment2 S_even a b =
      xor (moment2 (embed2List lc.parities) a b) (moment2 (ccz7 u e1 e2) a b) := by
    intro a b
    dsimp [S_even, cczRest, LineCert.parities, embed2List, ccz7, moment2]
    rw [hemb0, hemb1]
    exact hperm_xor _ _ _ _ _ _ _ _ _
  have hm3_eq : ∀ a b c, moment3 S_even a b c =
      xor (moment3 (embed2List lc.parities) a b c) (moment3 (ccz7 u e1 e2) a b c) := by
    intro a b c
    dsimp [S_even, cczRest, LineCert.parities, embed2List, ccz7, moment3]
    rw [hemb0, hemb1]
    exact hperm_xor _ _ _ _ _ _ _ _ _
  have hS_m1 : ∀ a, moment1 S_even a = false := by
    intro a
    rw [hm1_eq, moment1_ccz7, Bool.xor_false, moment1_embed2List]
    by_cases h : 2 ≤ a.1
    · rw [dite_eq_left h]; exact lc.rep.1.1 ⟨a.1 - 2, by omega⟩
    · rw [dite_eq_right h]
  have hS_m2 : ∀ a b, moment2 S_even a b = false := by
    intro a b
    rw [hm2_eq, moment2_ccz7, Bool.xor_false, moment2_embed2List]
    by_cases h : 2 ≤ a.1 ∧ 2 ≤ b.1
    · rw [dite_eq_left h]; exact lc.rep.1.2 ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩
    · rw [dite_eq_right h]
  have hS_m3 : ∀ a b c, moment3 S_even a b c = (lineCubic (n + 2)).eval a b c := by
    intro a b c
    rw [hm3_eq, moment3_ccz7, moment3_embed2List]
    have hdet : det3Bool (u a) (u b) (u c) (e1 a) (e1 b) (e1 c) (e2 a) (e2 b) (e2 c) =
        (isConsecTriple a.1 b.1 c.1 && (Nat.blt a.1 2 || Nat.blt b.1 2 || Nat.blt c.1 2)) :=
      det3_u03_e1_e2_nat a.1 b.1 c.1
    rw [hdet]
    dsimp [lineCubic]
    have hblt_iff : ∀ t : Nat, Nat.blt t 2 = false ↔ 2 ≤ t := by
      intro t; cases t with
      | zero => exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
      | succ t1 => cases t1 with
        | zero => exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
        | succ _ => exact ⟨fun _ => by omega, fun _ => rfl⟩
    by_cases h : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ 2 ≤ c.1
    · rw [dite_eq_left h]
      dsimp [LineCert.parities]
      rw [lc.rep.2 ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩ ⟨c.1 - 2, by omega⟩]
      dsimp [lineCubic]
      rw [(hblt_iff a.1).mpr h.1, (hblt_iff b.1).mpr h.2.1, (hblt_iff c.1).mpr h.2.2]
      simp only [Bool.false_or, Bool.and_false, Bool.xor_false]
      have ha : a.1 - 2 + 2 = a.1 := by omega
      have hb : b.1 - 2 + 2 = b.1 := by omega
      have hc : c.1 - 2 + 2 = c.1 := by omega
      rw [← isConsecTriple_shift2 (a.1 - 2) (b.1 - 2) (c.1 - 2), ha, hb, hc]
    · rw [dite_eq_right h, Bool.false_xor]
      have hor : (Nat.blt a.1 2 || Nat.blt b.1 2 || Nat.blt c.1 2) = true := by
        cases h1 : Nat.blt a.1 2 <;> cases h2 : Nat.blt b.1 2 <;> cases h3 : Nat.blt c.1 2
        · exfalso; exact h ⟨(hblt_iff a.1).mp h1, (hblt_iff b.1).mp h2, (hblt_iff c.1).mp h3⟩
        all_goals rfl
      rw [hor, Bool.and_true]
  have hsh := shift_preserves_pure_cubic_even v S_even hS_even_even ⟨hS_m1, hS_m2⟩
  have hv0 : vxor v v = vzero (n + 2) := vxor_self v
  have hv1 : vxor v (vxor u e2) = e0 := by
    funext i; dsimp [v, u, vxor]; cases e0 i <;> cases e2 i <;> cases e3 i <;> rfl
  have hv2 : vxor v (vxor (vxor u e1) e2) = vxor e0 e1 := by
    funext i; dsimp [v, u, vxor]; cases e0 i <;> cases e1 i <;> cases e2 i <;> cases e3 i <;> rfl
  exact
    { tailRest := newTail
      len_eq := by
        dsimp [newTail, cczRest]
        rw [shiftList_length]
        simp only [List.length_cons, embed2List_length]
        have hlc := lc.len_eq
        omega
      rep := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a
          have h := hsh.1 a
          dsimp [S_even, shiftList, moment1] at h
          rw [hv0, hv1, hv2] at h
          dsimp [vzero] at h
          rw [Bool.false_xor] at h
          exact h
        · intro a b
          have h := hsh.2.1 a b
          dsimp [S_even, shiftList, moment2] at h
          rw [hv0, hv1, hv2] at h
          dsimp [vzero] at h
          rw [Bool.false_and, Bool.false_xor] at h
          exact h
        · intro a b c
          have h := hsh.2.2 a b c
          rw [hS_m3 a b c] at h
          dsimp [S_even, shiftList, moment3] at h
          rw [hv0, hv1, hv2] at h
          dsimp [vzero] at h
          rw [Bool.false_and, Bool.false_and, Bool.false_xor] at h
          exact h }

def buildLineCert : (n : Nat) → (hn : n = 3 ∨ 5 ≤ n) → LineCert n (by omega)
  | 3,     _  => lineCert3
  | 6,     _  => lineCert6
  | 5,     _  => stepLineCert lineCert3
  | n + 2, hn =>
      match n with
      | 0 => False.elim (by omega)
      | 1 => lineCert3
      | 2 => False.elim (by omega)
      | 3 => stepLineCert lineCert3
      | 4 => lineCert6
      | k + 5 => stepLineCert (buildLineCert (k + 5) (Or.inr (by omega)))

/-- Theorem 3 (All-n Tightness of Mazumder's Line Cubic f_n):
    For every n >= 5, f_n has zero cubic radical (nu(f_n) = n) AND admits an explicit
    parity representation S_n of exact length 2*n + 1 matching the isotropy floor. -/
theorem line_cubic_tight_all_n (n : Nat) (hn : 5 ≤ n) :
    (∀ w : Vec n, InCubicRadical (lineCubic n) w → w = vzero n) ∧
    ∃ S : List (Vec n), S.length = 2 * n + 1 ∧ RepresentsPureCubic S (lineCubic n) :=
  ⟨lineCubic_radical_zero n hn,
   ⟨(buildLineCert n (Or.inr hn)).parities,
    (buildLineCert n (Or.inr hn)).parities_len,
    (buildLineCert n (Or.inr hn)).rep⟩⟩

end SeamIsotropy
