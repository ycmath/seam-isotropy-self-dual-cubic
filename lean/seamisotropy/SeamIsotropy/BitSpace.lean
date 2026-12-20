/-
  SeamIsotropy.BitSpace — Constructive F_2 vector spaces (Vec n = Fin n -> Bool),
  XOR/AND arithmetic, Hamming weight, inner and triple products, deterministic
  Fin search, and constructive equality (choice-free).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/

namespace SeamIsotropy

/-! ### 1. Vectors, matrices, and constructive Fin equality / search -/

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Mat (m n : Nat) := Fin m → Fin n → Bool

def beqFin {n : Nat} (i j : Fin n) : Bool := Nat.beq i.1 j.1

theorem beqFin_self {n : Nat} (i : Fin n) : beqFin i i = true :=
  Nat.beq_refl i.1

theorem beqFin_comm {n : Nat} (i j : Fin n) : beqFin i j = beqFin j i := by
  dsimp [beqFin]
  cases h1 : Nat.beq i.1 j.1 <;> cases h2 : Nat.beq j.1 i.1
  · rfl
  · have he := Nat.eq_of_beq_eq_true h2; rw [he, Nat.beq_refl] at h1; cases h1
  · have he := Nat.eq_of_beq_eq_true h1; rw [he, Nat.beq_refl] at h2; cases h2
  · rfl

theorem beqFin_true_iff {n : Nat} (i j : Fin n) : beqFin i j = true ↔ i = j :=
  ⟨fun h => Fin.ext (Nat.eq_of_beq_eq_true h), fun h => by rw [h]; exact beqFin_self j⟩

theorem beqFin_false_iff {n : Nat} (i j : Fin n) : beqFin i j = false ↔ i ≠ j := by
  constructor
  · intro hf heq; rw [(beqFin_true_iff i j).mpr heq] at hf; cases hf
  · intro hne
    cases hb : beqFin i j
    · rfl
    · exact False.elim (hne ((beqFin_true_iff i j).mp hb))

def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0,     _ => none
  | n + 1, f =>
      match findFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | some i => some ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      | none   =>
          match f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => some ⟨n, Nat.lt_succ_self n⟩
          | false => none

theorem findFin_some : (n : Nat) → (f : Fin n → Bool) → (i : Fin n) →
    findFin n f = some i → f i = true
  | 0,     _, i, _ => Fin.elim0 i
  | n + 1, f, i, h => by
      dsimp [findFin] at h
      cases hs : findFin n (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) with
      | some k =>
          rw [hs] at h; cases h
          exact findFin_some n (fun x => f ⟨x.1, Nat.lt_succ_of_lt x.2⟩) k hs
      | none =>
          rw [hs] at h
          cases hb : f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => rw [hb] at h; cases h; exact hb
          | false => rw [hb] at h; cases h

theorem findFin_none : (n : Nat) → (f : Fin n → Bool) →
    findFin n f = none → ∀ i : Fin n, f i = false
  | 0,     _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
      dsimp [findFin] at h
      cases hs : findFin n (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) with
      | some k => rw [hs] at h; cases h
      | none =>
          rw [hs] at h
          cases hb : f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => rw [hb] at h; cases h
          | false =>
              by_cases hilt : i.1 < n
              · exact findFin_none n (fun x => f ⟨x.1, Nat.lt_succ_of_lt x.2⟩) hs ⟨i.1, hilt⟩
              · have hin : i.1 = n := by omega
                have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
                rw [hieq]; exact hb

/-! ### 2. Constructive XOR fold and Nat count over Fin n -/

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => false
  | n + 1, f => xor (xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

theorem xorFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → xorFin n f = xorFin n g
  | 0,     _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [xorFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩,
          xorFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem xorFin_false : (n : Nat) → xorFin n (fun _ => false) = false
  | 0     => rfl
  | n + 1 => by dsimp [xorFin]; rw [xorFin_false n]; rfl

theorem xorFin_xor : (n : Nat) → (f g : Fin n → Bool) →
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g)
  | 0,     _, _ => rfl
  | n + 1, f, g => by
      dsimp [xorFin]
      rw [xorFin_xor n]
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;>
        cases xorFin n (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_and_left : (n : Nat) → (c : Bool) → (f : Fin n → Bool) →
    xorFin n (fun i => c && f i) = (c && xorFin n f)
  | 0,     c, _ => by cases c <;> rfl
  | n + 1, c, f => by
      dsimp [xorFin]
      rw [xorFin_and_left n c]
      cases c <;> cases f ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_and_right : (n : Nat) → (f : Fin n → Bool) → (c : Bool) →
    xorFin n (fun i => f i && c) = (xorFin n f && c)
  | 0,     _, c => by cases c <;> rfl
  | n + 1, f, c => by
      dsimp [xorFin]
      rw [xorFin_and_right n _ c]
      cases c <;> cases f ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_swap : (n1 n2 : Nat) → (f : Fin n1 → Fin n2 → Bool) →
    xorFin n1 (fun i => xorFin n2 (fun j => f i j)) =
    xorFin n2 (fun j => xorFin n1 (fun i => f i j))
  | 0,     n2, _ => (xorFin_false n2).symm
  | n1 + 1, n2, f => by
      dsimp [xorFin]
      rw [xorFin_swap n1 n2, ← xorFin_xor]

theorem xorFin_delta_left : (n : Nat) → (k : Fin n) → (f : Fin n → Bool) →
    xorFin n (fun i => beqFin k i && f i) = f k
  | 0,     k, _ => Fin.elim0 k
  | n + 1, ⟨kv, hkv⟩, f => by
      dsimp [xorFin]
      by_cases hkn : kv = n
      · subst hkn
        have hrest : ∀ i : Fin kv,
            (beqFin (⟨kv, hkv⟩ : Fin (kv + 1)) ⟨i.1, Nat.lt_succ_of_lt i.2⟩ &&
              f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = false := by
          intro ⟨iv, hiv⟩
          have hne : (⟨kv, hkv⟩ : Fin (kv + 1)) ≠ ⟨iv, Nat.lt_succ_of_lt hiv⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          rw [(beqFin_false_iff _ _).mpr hne, Bool.false_and]
        rw [xorFin_congr kv hrest, xorFin_false kv, Bool.false_xor]
        have heq : (⟨kv, hkv⟩ : Fin (kv + 1)) = ⟨kv, Nat.lt_succ_self kv⟩ := rfl
        rw [beqFin_self, Bool.true_and]
      · have hlt : kv < n := by omega
        have htop_ne : (⟨kv, hkv⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq; exact hkn (congrArg Fin.val heq)
        have hsub : ∀ i : Fin n,
            (beqFin (⟨kv, hkv⟩ : Fin (n + 1)) ⟨i.1, Nat.lt_succ_of_lt i.2⟩ &&
              f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            (beqFin (⟨kv, hlt⟩ : Fin n) i && f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          intro i; rfl
        rw [(beqFin_false_iff _ _).mpr htop_ne, Bool.false_and, Bool.xor_false,
            xorFin_congr n hsub, xorFin_delta_left n ⟨kv, hlt⟩]

theorem xorFin_delta_right {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFin n (fun i => f i && beqFin i k) = f k := by
  have h : ∀ i : Fin n, (f i && beqFin i k) = (beqFin k i && f i) := by
    intro i; rw [beqFin_comm i k, Bool.and_comm]
  rw [xorFin_congr n h, xorFin_delta_left n k f]

def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0,     _ => 0
  | n + 1, f => countFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                cond (f ⟨n, Nat.lt_succ_self n⟩) 1 0

theorem countFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → countFin n f = countFin n g
  | 0,     _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [countFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩,
          countFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem countFin_le : (n : Nat) → (f g : Fin n → Bool) →
    (∀ i, f i = true → g i = true) → countFin n f ≤ countFin n g
  | 0,     _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
      dsimp [countFin]
      have ih := countFin_le n
        (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i hi => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
      cases hfn : f ⟨n, Nat.lt_succ_self n⟩
      · cases g ⟨n, Nat.lt_succ_self n⟩ <;> dsimp [cond] <;> omega
      · have hgn := h ⟨n, Nat.lt_succ_self n⟩ hfn
        rw [hgn]; dsimp [cond]; omega

theorem countFin_le_n : (n : Nat) → (f : Fin n → Bool) → countFin n f ≤ n
  | 0,     _ => Nat.le_refl 0
  | n + 1, f => by
      dsimp [countFin]
      have ih := countFin_le_n n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> dsimp [cond] <;> omega

theorem countFin_or_le : (n : Nat) → (f g : Fin n → Bool) →
    countFin n (fun i => f i || g i) ≤ countFin n f + countFin n g
  | 0,     _, _ => Nat.le_refl 0
  | n + 1, f, g => by
      dsimp [countFin]
      have ih := countFin_or_le n
        (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;>
        simp only [Bool.false_or, Bool.true_or, cond] <;> omega

theorem countFin_false : (n : Nat) → countFin n (fun _ => false) = 0
  | 0     => rfl
  | n + 1 => by dsimp [countFin, cond]; rw [countFin_false n]

theorem countFin_true : (n : Nat) → countFin n (fun _ => true) = n
  | 0     => rfl
  | n + 1 => by dsimp [countFin, cond]; rw [countFin_true n]

theorem countFin_delta : (n : Nat) → (k : Fin n) →
    countFin n (fun i => beqFin i k) = 1
  | 0,     k => Fin.elim0 k
  | n + 1, ⟨kv, hkv⟩ => by
      dsimp [countFin]
      by_cases hkn : kv = n
      · subst hkn
        have hzero : countFin kv (fun i : Fin kv =>
            beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (kv + 1)) ⟨kv, hkv⟩) = 0 := by
          have hz : ∀ i : Fin kv,
              beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (kv + 1)) ⟨kv, hkv⟩ = false := by
            intro ⟨iv, hiv⟩
            apply (beqFin_false_iff _ _).mpr
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          rw [countFin_congr kv hz, countFin_false kv]
        rw [hzero, beqFin_self]; rfl
      · have hlt : kv < n := by omega
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨kv, hkv⟩ := by
          intro heq; exact hkn (congrArg Fin.val heq).symm
        rw [(beqFin_false_iff _ _).mpr hne]
        have hsub : countFin n (fun i : Fin n =>
            beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ⟨kv, hkv⟩) =
            countFin n (fun i : Fin n => beqFin i ⟨kv, hlt⟩) := rfl
        rw [hsub, countFin_delta n ⟨kv, hlt⟩]; rfl

theorem xorFin_eq_countFin_mod2 : (n : Nat) → (f : Fin n → Bool) →
    xorFin n f = Nat.beq (countFin n f % 2) 1
  | 0,     _ => rfl
  | n + 1, f => by
      dsimp [xorFin, countFin]
      rw [xorFin_eq_countFin_mod2 n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      let c := countFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      change xor (Nat.beq (c % 2) 1) (f ⟨n, Nat.lt_succ_self n⟩) =
             Nat.beq ((c + cond (f ⟨n, Nat.lt_succ_self n⟩) 1 0) % 2) 1
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> dsimp [cond]
      · simp only [Bool.xor_false]
      · cases hm : c % 2 with
        | zero =>
            have h1 : (c + 1) % 2 = 1 := by omega
            rw [h1]; rfl
        | succ r =>
            have hr : r = 0 := by omega
            subst hr
            have h0 : (c + 1) % 2 = 0 := by omega
            rw [h0]; rfl

/-! ### 3. F_2 Vector Operations, Schur Product, and Constructive Equality -/

def vzero (n : Nat) : Vec n := fun _ => false
def vone (n : Nat) : Vec n := fun _ => true
def vxor {n : Nat} (u v : Vec n) : Vec n := fun i => xor (u i) (v i)
def vand {n : Nat} (u v : Vec n) : Vec n := fun i => u i && v i
def vdot {n : Nat} (u v : Vec n) : Bool := xorFin n (fun i => u i && v i)
def vtriple {n : Nat} (u v w : Vec n) : Bool := xorFin n (fun i => u i && v i && w i)
def unitVec (n : Nat) (r : Fin n) : Vec n := fun i => beqFin i r
def vweight {n : Nat} (v : Vec n) : Nat := countFin n v

def vbeq {n : Nat} (u v : Vec n) : Bool :=
  match findFin n (fun i => xor (u i) (v i)) with
  | none   => true
  | some _ => false

theorem vbeq_true_iff {n : Nat} (u v : Vec n) : vbeq u v = true ↔ u = v := by
  dsimp [vbeq]
  cases hf : findFin n (fun i => xor (u i) (v i)) with
  | none =>
      constructor
      · intro _
        funext i
        have h := findFin_none n _ hf i
        cases hu : u i <;> cases hv : v i <;> rw [hu, hv] at h <;> first | rfl | cases h
      · intro _; rfl
  | some i =>
      constructor
      · intro h; cases h
      · intro heq
        have h := findFin_some n _ i hf
        rw [heq] at h
        cases hv : v i <;> rw [hv] at h <;> cases h

theorem vbeq_false_iff {n : Nat} (u v : Vec n) : vbeq u v = false ↔ u ≠ v := by
  constructor
  · intro hf heq; rw [(vbeq_true_iff u v).mpr heq] at hf; cases hf
  · intro hne
    cases hb : vbeq u v
    · rfl
    · exact False.elim (hne ((vbeq_true_iff u v).mp hb))

theorem vxor_self {n : Nat} (u : Vec n) : vxor u u = vzero n := by
  funext i; dsimp [vxor, vzero]; cases u i <;> rfl

theorem vxor_comm {n : Nat} (u v : Vec n) : vxor u v = vxor v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

theorem vxor_assoc {n : Nat} (u v w : Vec n) : vxor (vxor u v) w = vxor u (vxor v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem vxor_zero_left {n : Nat} (u : Vec n) : vxor (vzero n) u = u := by
  funext i; exact Bool.false_xor (u i)

theorem vxor_zero_right {n : Nat} (u : Vec n) : vxor u (vzero n) = u := by
  funext i; exact Bool.xor_false (u i)

theorem vdot_comm {n : Nat} (u v : Vec n) : vdot u v = vdot v u :=
  xorFin_congr n (fun i => Bool.and_comm (u i) (v i))

theorem vdot_vxor_left {n : Nat} (u v w : Vec n) :
    vdot (vxor u v) w = xor (vdot u w) (vdot v w) := by
  dsimp [vdot, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr n (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem vdot_vxor_right {n : Nat} (u v w : Vec n) :
    vdot u (vxor v w) = xor (vdot u v) (vdot u w) := by
  rw [vdot_comm, vdot_vxor_left, vdot_comm v u, vdot_comm w u]

theorem vdot_one_left {n : Nat} (u : Vec n) : vdot (vone n) u = xorFin n u := by
  dsimp [vdot, vone]
  exact xorFin_congr n (fun i => Bool.true_and (u i))

theorem vdot_self {n : Nat} (u : Vec n) : vdot u u = xorFin n u := by
  dsimp [vdot]
  exact xorFin_congr n (fun i => by cases u i <;> rfl)

theorem vtriple_eq_vdot_vand {n : Nat} (u v w : Vec n) :
    vtriple u v w = vdot (vand u v) w := rfl

theorem vtriple_one_left {n : Nat} (v w : Vec n) :
    vtriple (vone n) v w = vdot v w := by
  dsimp [vtriple, vdot, vone]
  exact xorFin_congr n (fun i => by cases v i <;> cases w i <;> rfl)

theorem vtriple_symm_12 {n : Nat} (u v w : Vec n) : vtriple u v w = vtriple v u w :=
  xorFin_congr n (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem vtriple_symm_23 {n : Nat} (u v w : Vec n) : vtriple u v w = vtriple u w v :=
  xorFin_congr n (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem vtriple_vxor_left {n : Nat} (u1 u2 v w : Vec n) :
    vtriple (vxor u1 u2) v w = xor (vtriple u1 v w) (vtriple u2 v w) := by
  dsimp [vtriple, vxor]
  rw [← xorFin_xor]
  exact xorFin_congr n (fun i => by cases u1 i <;> cases u2 i <;> cases v i <;> cases w i <;> rfl)

theorem vweight_vand_add_vxor : {n : Nat} → (u v : Vec n) →
    vweight (vxor u v) + 2 * vweight (vand u v) = vweight u + vweight v
  | 0,     _, _ => rfl
  | k + 1, u, v => by
      have ih : countFin k (fun i => xor (u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) +
                2 * countFin k (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩ && v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
                countFin k (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                countFin k (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
        vweight_vand_add_vxor
          (fun i : Fin k => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      dsimp [vweight, countFin, vxor, vand]
      have hstep : cond (xor (u ⟨k, Nat.lt_succ_self k⟩) (v ⟨k, Nat.lt_succ_self k⟩)) 1 0 +
          2 * cond (u ⟨k, Nat.lt_succ_self k⟩ && v ⟨k, Nat.lt_succ_self k⟩) 1 0 =
          cond (u ⟨k, Nat.lt_succ_self k⟩) 1 0 + cond (v ⟨k, Nat.lt_succ_self k⟩) 1 0 := by
        cases u ⟨k, Nat.lt_succ_self k⟩ <;> cases v ⟨k, Nat.lt_succ_self k⟩ <;> rfl
      omega

end SeamIsotropy
