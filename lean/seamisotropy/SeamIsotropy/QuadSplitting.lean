/-
  SeamIsotropy.QuadSplitting — All-n Universal Quadratic-Product Splitting Lemma
  (Dickson ranks k = 0, 1, 2, >= 3), the K_3-Parity Obstruction (ruling out k >= 3
  for degree-4 cancellation in 2g + 4cg), universal k = 2 degree-4 cancellation
  support and cubic-tensor splitting, and the Exact All-n Case-3 Hybrid-Switch Splice.

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.BucketSplice

namespace SeamIsotropy

/-! ### 1. Alternating Bilinear Forms, Exterior Wedge, and Cubic Product -/

/-- A symmetric zero-diagonal bilinear form (element of Lambda^2 (F_2^n)*). -/
structure SymAlt2 (n : Nat) where
  eval : Fin n → Fin n → Bool
  symm : ∀ a b, eval a b = eval b a
  diag : ∀ a, eval a a = false

/-- Pairwise distinctness of 4 indices in Fin n. -/
def Distinct4 {n : Nat} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Pairwise distinctness of 3 indices in Fin n. -/
def Distinct3 {n : Nat} (a b c : Fin n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- Degree-4 exterior wedge (Q1 ∧ Q2)_{a,b,c,d} in Lambda^4 (F_2^n)*:
    exact coefficient of x_a x_b x_c x_d in the product q_1(x) * q_2(x) over F_2. -/
def wedge22 {n : Nat} (Q1 Q2 : Fin n → Fin n → Bool) (a b c d : Fin n) : Bool :=
  xor (Q1 a b && Q2 c d)
    (xor (Q1 a c && Q2 b d)
      (xor (Q1 a d && Q2 b c)
        (xor (Q1 b c && Q2 a d)
          (xor (Q1 b d && Q2 a c)
               (Q1 c d && Q2 a b)))))

/-- Degree-3 component of the Boolean product q_1(x) * q_2(x) over F_2 on distinct (a, b, c):
    exact coefficient of x_a x_b x_c in q_1(x) * q_2(x). -/
def prodDeg3 {n : Nat} (Q1 Q2 : Fin n → Fin n → Bool) (a b c : Fin n) : Bool :=
  xor (Q1 a b && Q2 a c)
    (xor (Q1 a c && Q2 a b)
      (xor (Q1 a b && Q2 b c)
        (xor (Q1 b c && Q2 a b)
          (xor (Q1 a c && Q2 b c)
               (Q1 b c && Q2 a c)))))

private theorem prodDeg3_sym12_bool (p12 p13 p23 q12 q13 q23 : Bool) :
    xor (p12 && q13) (xor (p13 && q12) (xor (p12 && q23)
      (xor (p23 && q12) (xor (p13 && q23) (p23 && q13))))) =
    xor (p12 && q23) (xor (p23 && q12) (xor (p12 && q13)
      (xor (p13 && q12) (xor (p23 && q13) (p13 && q23))))) := by
  revert p12 p13 p23 q12 q13 q23; decide

private theorem prodDeg3_sym23_bool (p12 p13 p23 q12 q13 q23 : Bool) :
    xor (p12 && q13) (xor (p13 && q12) (xor (p12 && q23)
      (xor (p23 && q12) (xor (p13 && q23) (p23 && q13))))) =
    xor (p13 && q12) (xor (p12 && q13) (xor (p13 && q23)
      (xor (p23 && q13) (xor (p12 && q23) (p23 && q12))))) := by
  revert p12 p13 p23 q12 q13 q23; decide

theorem prodDeg3_sym12 {n : Nat} (Q1 Q2 : Fin n → Fin n → Bool)
    (h1 : ∀ x y, Q1 x y = Q1 y x) (h2 : ∀ x y, Q2 x y = Q2 y x) (a b c : Fin n) :
    prodDeg3 Q1 Q2 a b c = prodDeg3 Q1 Q2 b a c := by
  dsimp [prodDeg3]
  rw [h1 b a, h2 b a]
  exact prodDeg3_sym12_bool (Q1 a b) (Q1 a c) (Q1 b c) (Q2 a b) (Q2 a c) (Q2 b c)

theorem prodDeg3_sym23 {n : Nat} (Q1 Q2 : Fin n → Fin n → Bool)
    (h1 : ∀ x y, Q1 x y = Q1 y x) (h2 : ∀ x y, Q2 x y = Q2 y x) (a b c : Fin n) :
    prodDeg3 Q1 Q2 a b c = prodDeg3 Q1 Q2 a c b := by
  dsimp [prodDeg3]
  rw [h1 c b, h2 c b]
  exact prodDeg3_sym23_bool (Q1 a b) (Q1 a c) (Q1 b c) (Q2 a b) (Q2 a c) (Q2 b c)

theorem wedge12_sym12 {n : Nat} (v : Vec n) (Q : Fin n → Fin n → Bool)
    (hQ : ∀ x y, Q x y = Q y x) (a b c : Fin n) :
    wedge12 v Q a b c = wedge12 v Q b a c := by
  dsimp [wedge12]
  rw [hQ b a]
  have hb : ∀ x y z : Bool, xor x (xor y z) = xor y (xor x z) := by decide
  exact hb _ _ _

theorem wedge12_sym23 {n : Nat} (v : Vec n) (Q : Fin n → Fin n → Bool)
    (hQ : ∀ x y, Q x y = Q y x) (a b c : Fin n) :
    wedge12 v Q a b c = wedge12 v Q a c b := by
  dsimp [wedge12]
  rw [hQ c b]
  have hb : ∀ x y z : Bool, xor x (xor y z) = xor x (xor z y) := by decide
  exact hb _ _ _

/-- Canonical rank-2k Dickson normal form sum_{p < k} x_{2p} x_{2p+1} on Fin n. -/
def qDickson (n k : Nat) (a b : Fin n) : Bool :=
  decide (a.1 < 2 * k ∧ b.1 < 2 * k ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1)

theorem qDickson_symm (n k : Nat) (a b : Fin n) :
    qDickson n k a b = qDickson n k b a := by
  dsimp [qDickson]
  by_cases h : a.1 < 2 * k ∧ b.1 < 2 * k ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1
  · have h' : b.1 < 2 * k ∧ a.1 < 2 * k ∧ b.1 / 2 = a.1 / 2 ∧ b.1 ≠ a.1 :=
      ⟨h.2.1, h.1, h.2.2.1.symm, fun e => h.2.2.2 e.symm⟩
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬(b.1 < 2 * k ∧ a.1 < 2 * k ∧ b.1 / 2 = a.1 / 2 ∧ b.1 ≠ a.1) := by
      intro hb
      exact h ⟨hb.2.1, hb.1, hb.2.2.1.symm, fun e => hb.2.2.2 e.symm⟩
    rw [decide_eq_false h, decide_eq_false h']

theorem qDickson_diag (n k : Nat) (a : Fin n) :
    qDickson n k a a = false := by
  dsimp [qDickson]
  exact decide_eq_false (fun h => h.2.2.2 rfl)

theorem qDickson_pair_true {n k : Nat} (p : Nat) (hp : p < k)
    (h0 : 2 * p < n) (h1 : 2 * p + 1 < n) :
    qDickson n k ⟨2 * p, h0⟩ ⟨2 * p + 1, h1⟩ = true := by
  dsimp [qDickson]
  apply decide_eq_true
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem qDickson_unique_partner {n k : Nat} {a b c : Fin n}
    (hab : qDickson n k a b = true) (hac : qDickson n k a c = true) : b = c := by
  dsimp [qDickson] at hab hac
  have h1 := of_decide_eq_true hab
  have h2 := of_decide_eq_true hac
  apply Fin.ext
  omega

theorem qDickson_false_of_ne_block {n k : Nat} {a b : Fin n}
    (h : a.1 / 2 ≠ b.1 / 2) : qDickson n k a b = false := by
  dsimp [qDickson]
  exact decide_eq_false (fun hc => h hc.2.2.1)

theorem qDickson_zero (n : Nat) (a b : Fin n) :
    qDickson n 0 a b = false := by
  dsimp [qDickson]
  exact decide_eq_false (fun h => by omega)

theorem qDickson_one {n : Nat} (h2 : 2 ≤ n) (a b : Fin n) :
    qDickson n 1 a b = qPair ⟨0, by omega⟩ ⟨1, by omega⟩ a b := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  change qDickson n 1 a b = qPair f0 f1 a b
  by_cases ha0 : a = f0
  · subst ha0
    by_cases hb1 : b = f1
    · subst hb1
      have hL : qDickson n 1 f0 f1 = true := qDickson_pair_true 0 (by omega) (by omega) (by omega)
      rw [hL, qPair_self f0 f1]
    · have hL : qDickson n 1 f0 b = false := by
        dsimp [qDickson]
        exact decide_eq_false (fun h => hb1 (Fin.ext (by dsimp [f0, f1] at h ⊢; omega)))
      have hR : qPair f0 f1 f0 b = false := by
        dsimp [qPair]
        rw [(beqFin_false_iff b f1).mpr hb1,
            (beqFin_false_iff f0 f1).mpr (fun e => by have := congrArg Fin.val e; dsimp [f0, f1] at this; omega)]
        rfl
      rw [hL, hR]
  · by_cases ha1 : a = f1
    · subst ha1
      by_cases hb0 : b = f0
      · subst hb0
        rw [qDickson_symm, qPair_symm]
        have hL : qDickson n 1 f0 f1 = true := qDickson_pair_true 0 (by omega) (by omega) (by omega)
        rw [hL, qPair_self f0 f1]
      · have hL : qDickson n 1 f1 b = false := by
          dsimp [qDickson]
          exact decide_eq_false (fun h => hb0 (Fin.ext (by dsimp [f0, f1] at h ⊢; omega)))
        have hR : qPair f0 f1 f1 b = false := by
          dsimp [qPair]
          rw [(beqFin_false_iff b f0).mpr hb0,
              (beqFin_false_iff f1 f0).mpr (fun e => by have := congrArg Fin.val e; dsimp [f0, f1] at this; omega)]
          rfl
        rw [hL, hR]
    · have hL : qDickson n 1 a b = false := by
        dsimp [qDickson]
        apply decide_eq_false; intro h
        have hv : a.1 = 0 ∨ a.1 = 1 := by omega
        rcases hv with h0 | h1
        · exact ha0 (Fin.ext h0)
        · exact ha1 (Fin.ext h1)
      have hR : qPair f0 f1 a b = false := by
        dsimp [qPair]
        rw [(beqFin_false_iff a f0).mpr ha0, (beqFin_false_iff a f1).mpr ha1]; rfl
      rw [hL, hR]

theorem qDickson_two {n : Nat} (h4 : 4 ≤ n) (a b : Fin n) :
    qDickson n 2 a b =
      qRank4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ a b := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  change qDickson n 2 a b = qRank4 f0 f1 f2 f3 a b
  have h1 : qPair f0 f1 a b = qDickson n 1 a b := (qDickson_one (by omega) a b).symm
  dsimp [qRank4]
  rw [h1]
  have h2 : qPair f2 f3 a b = decide (2 ≤ a.1 ∧ a.1 < 4 ∧ 2 ≤ b.1 ∧ b.1 < 4 ∧ a.1 ≠ b.1) := by
    by_cases ha2 : a = f2
    · subst ha2
      by_cases hb3 : b = f3
      · subst hb3
        rw [qPair_self f2 f3]; apply Eq.symm; apply decide_eq_true; dsimp [f2, f3]; decide
      · have hL : qPair f2 f3 f2 b = false := by
          dsimp [qPair]
          rw [(beqFin_false_iff b f3).mpr hb3,
              (beqFin_false_iff f2 f3).mpr (fun e => by have := congrArg Fin.val e; dsimp [f2, f3] at this; omega)]
          rfl
        rw [hL]; apply Eq.symm; apply decide_eq_false; intro h
        apply hb3; apply Fin.ext; dsimp [f2, f3] at h ⊢; omega
    · by_cases ha3 : a = f3
      · subst ha3
        by_cases hb2 : b = f2
        · subst hb2
          rw [qPair_symm, qPair_self f2 f3]; apply Eq.symm; apply decide_eq_true; dsimp [f2, f3]; decide
        · have hL : qPair f2 f3 f3 b = false := by
            dsimp [qPair]
            rw [(beqFin_false_iff b f2).mpr hb2,
                (beqFin_false_iff f3 f2).mpr (fun e => by have := congrArg Fin.val e; dsimp [f2, f3] at this; omega)]
            rfl
          rw [hL]; apply Eq.symm; apply decide_eq_false; intro h
          apply hb2; apply Fin.ext; dsimp [f2, f3] at h ⊢; omega
      · have hL : qPair f2 f3 a b = false := by
          dsimp [qPair]
          rw [(beqFin_false_iff a f2).mpr ha2, (beqFin_false_iff a f3).mpr ha3]; rfl
        rw [hL]; apply Eq.symm; apply decide_eq_false; intro h
        have hv : a.1 = 2 ∨ a.1 = 3 := by omega
        rcases hv with h2' | h3'
        · exact ha2 (Fin.ext h2')
        · exact ha3 (Fin.ext h3')
  rw [h2]
  dsimp [qDickson]
  by_cases hp1 : a.1 < 2 ∧ b.1 < 2 ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1
  · have hA : a.1 < 4 ∧ b.1 < 4 ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1 := ⟨by omega, by omega, hp1.2.2.1, hp1.2.2.2⟩
    have hB : ¬(2 ≤ a.1 ∧ a.1 < 4 ∧ 2 ≤ b.1 ∧ b.1 < 4 ∧ a.1 ≠ b.1) :=
      fun h => Nat.not_le_of_gt hp1.1 h.1
    rw [decide_eq_true hA, decide_eq_true hp1, decide_eq_false hB]; rfl
  · by_cases hp2 : 2 ≤ a.1 ∧ a.1 < 4 ∧ 2 ≤ b.1 ∧ b.1 < 4 ∧ a.1 ≠ b.1
    · have hA : a.1 < 4 ∧ b.1 < 4 ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1 := ⟨by omega, by omega, by omega, hp2.2.2.2.2⟩
      rw [decide_eq_true hA, decide_eq_false hp1, decide_eq_true hp2]; rfl
    · have hA : ¬(a.1 < 4 ∧ b.1 < 4 ∧ a.1 / 2 = b.1 / 2 ∧ a.1 ≠ b.1) := by
        intro h; by_cases hlt : a.1 < 2
        · exact hp1 ⟨hlt, by omega, h.2.2.1, h.2.2.2⟩
        · exact hp2 ⟨by omega, h.1, by omega, h.2.1, h.2.2.2⟩
      rw [decide_eq_false hA, decide_eq_false hp1, decide_eq_false hp2]; rfl

/-! ### 2. Universal Quadratic-Product Splitting Lemma (All n, All Ranks k) -/

private theorem qPair_false_of_ne {n : Nat} {i0 i1 x y : Fin n}
    (hx0 : x ≠ i0) (hx1 : x ≠ i1) : qPair i0 i1 x y = false := by
  dsimp [qPair]
  rw [(beqFin_false_iff x i0).mpr hx0, (beqFin_false_iff x i1).mpr hx1]
  rfl

/-- Explicit linear form ell_1 for rank-2 (k = 1) quadratic-product splitting. -/
def splitEllRank2 {n : Nat} (i0 i1 : Fin n) (Q2 : Fin n → Fin n → Bool) : Vec n :=
  fun j => if beqFin j i0 || beqFin j i1 then false else xor (Q2 i0 j) (Q2 i1 j)

/-- Rank-2 (k = 1) Quadratic-Product Splitting (all n):
    Q_{i0,i1} ∧ Q2 = 0 forces Q2 to vanish off pairs touching {i0, i1},
    and prodDeg3 Q_{i0,i1} Q2 = splitEllRank2 ∧ Q_{i0,i1} on all distinct triples. -/
theorem quad_split_rank2 {n : Nat} {i0 i1 : Fin n} (h01 : i0 ≠ i1) (Q2 : SymAlt2 n)
    (hw : ∀ a b c d, Distinct4 a b c d → wedge22 (qPair i0 i1) Q2.eval a b c d = false) :
    (∀ c d, c ≠ i0 → c ≠ i1 → d ≠ i0 → d ≠ i1 → Q2.eval c d = false) ∧
    (∀ a b c, Distinct3 a b c →
      prodDeg3 (qPair i0 i1) Q2.eval a b c =
        wedge12 (splitEllRank2 i0 i1 Q2.eval) (qPair i0 i1) a b c) := by
  have hout : ∀ c d, c ≠ i0 → c ≠ i1 → d ≠ i0 → d ≠ i1 → Q2.eval c d = false := by
    intro c d hc0 hc1 hd0 hd1
    by_cases hcd : c = d
    · subst hcd; exact Q2.diag c
    · have hd4 : Distinct4 i0 i1 c d :=
        ⟨h01, fun e => hc0 e.symm, fun e => hd0 e.symm,
         fun e => hc1 e.symm, fun e => hd1 e.symm, hcd⟩
      have h := hw i0 i1 c d hd4
      dsimp [wedge22] at h
      rw [qPair_self i0 i1,
          qPair_symm i0 i1 i0 c, qPair_false_of_ne hc0 hc1,
          qPair_symm i0 i1 i0 d, qPair_false_of_ne hd0 hd1,
          qPair_symm i0 i1 i1 c, qPair_false_of_ne hc0 hc1,
          qPair_symm i0 i1 i1 d, qPair_false_of_ne hd0 hd1,
          qPair_false_of_ne hc0 hc1] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
  refine ⟨hout, ?_⟩
  have hcheck : ∀ x y z : Fin n, Distinct3 x y z →
      qPair i0 i1 x y = true →
      prodDeg3 (qPair i0 i1) Q2.eval x y z =
        wedge12 (splitEllRank2 i0 i1 Q2.eval) (qPair i0 i1) x y z := by
    intro x y z ⟨hxy, hyz, hxz⟩ hqxy
    dsimp [qPair] at hqxy
    have hcases : (x = i0 ∧ y = i1) ∨ (x = i1 ∧ y = i0) := by
      cases hx0 : beqFin x i0 <;> cases hy1 : beqFin y i1 <;>
        cases hx1 : beqFin x i1 <;> cases hy0 : beqFin y i0 <;>
        rw [hx0, hy1, hx1, hy0] at hqxy <;>
        first
        | exact Or.inl ⟨(beqFin_true_iff _ _).mp hx0, (beqFin_true_iff _ _).mp hy1⟩
        | exact Or.inr ⟨(beqFin_true_iff _ _).mp hx1, (beqFin_true_iff _ _).mp hy0⟩
        | cases hqxy
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst x; subst y
      have hz0 : z ≠ i0 := fun e => hxz e.symm
      have hz1 : z ≠ i1 := fun e => hyz e.symm
      dsimp [prodDeg3, wedge12, splitEllRank2]
      rw [qPair_self i0 i1,
          qPair_symm i0 i1 i0 z, qPair_false_of_ne hz0 hz1,
          qPair_symm i0 i1 i1 z, qPair_false_of_ne hz0 hz1,
          (beqFin_false_iff z i0).mpr hz0, (beqFin_false_iff z i1).mpr hz1]
      simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
                 Bool.false_or, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    · subst x; subst y
      have hz1 : z ≠ i1 := fun e => hxz e.symm
      have hz0 : z ≠ i0 := fun e => hyz e.symm
      dsimp [prodDeg3, wedge12, splitEllRank2]
      rw [qPair_symm i0 i1 i1 i0, qPair_self i0 i1,
          qPair_symm i0 i1 i1 z, qPair_false_of_ne hz0 hz1,
          qPair_symm i0 i1 i0 z, qPair_false_of_ne hz0 hz1,
          (beqFin_false_iff z i0).mpr hz0, (beqFin_false_iff z i1).mpr hz1]
      simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
                 Bool.false_or, Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      exact Bool.xor_comm (Q2.eval i1 z) (Q2.eval i0 z)
  intro a b c ⟨hab, hbc, hac⟩
  cases habq : qPair i0 i1 a b with
  | true => exact hcheck a b c ⟨hab, hbc, hac⟩ habq
  | false =>
      cases hacq : qPair i0 i1 a c with
      | true =>
          rw [prodDeg3_sym23 _ _ (qPair_symm i0 i1) Q2.symm,
              wedge12_sym23 _ _ (qPair_symm i0 i1)]
          exact hcheck a c b ⟨hac, fun e => hbc e.symm, hab⟩ hacq
      | false =>
          cases hbcq : qPair i0 i1 b c with
          | true =>
              rw [prodDeg3_sym12 _ _ (qPair_symm i0 i1) Q2.symm,
                  prodDeg3_sym23 _ _ (qPair_symm i0 i1) Q2.symm,
                  wedge12_sym12 _ _ (qPair_symm i0 i1),
                  wedge12_sym23 _ _ (qPair_symm i0 i1)]
              exact hcheck b c a ⟨hbc, fun e => hac e.symm, fun e => hab e.symm⟩ hbcq
          | false =>
              dsimp [prodDeg3, wedge12]
              rw [habq, hacq, hbcq]
              simp only [Bool.false_and, Bool.and_false, Bool.false_xor]

private theorem qRank4_false_of_out {n : Nat} {i0 i1 i2 i3 x y : Fin n}
    (h0 : x ≠ i0) (h1 : x ≠ i1) (h2 : x ≠ i2) (h3 : x ≠ i3) :
    qRank4 i0 i1 i2 i3 x y = false := by
  dsimp [qRank4]
  rw [qPair_false_of_ne h0 h1, qPair_false_of_ne h2 h3]; rfl

private theorem qRank4_i2_i3 {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    qRank4 i0 i1 i2 i3 i2 i3 = true := by
  dsimp [qRank4]
  rw [qPair_false_of_ne (fun e => h02 e.symm) (fun e => h12 e.symm), qPair_self i2 i3]; rfl

private theorem qRank4_cross_false {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) :
    qRank4 i0 i1 i2 i3 i0 i2 = false ∧
    qRank4 i0 i1 i2 i3 i0 i3 = false ∧
    qRank4 i0 i1 i2 i3 i1 i2 = false ∧
    qRank4 i0 i1 i2 i3 i1 i3 = false := by
  have hq : ∀ x y : Fin n,
      (x ≠ i0 ∧ x ≠ i1 ∨ y ≠ i0 ∧ y ≠ i1) →
      (x ≠ i2 ∧ x ≠ i3 ∨ y ≠ i2 ∧ y ≠ i3) →
      qRank4 i0 i1 i2 i3 x y = false := by
    intro x y h01 h23
    dsimp [qRank4]
    have hp1 : qPair i0 i1 x y = false := by
      rcases h01 with ⟨hx0, hx1⟩ | ⟨hy0, hy1⟩
      · exact qPair_false_of_ne hx0 hx1
      · rw [qPair_symm]; exact qPair_false_of_ne hy0 hy1
    have hp2 : qPair i2 i3 x y = false := by
      rcases h23 with ⟨hx2, hx3⟩ | ⟨hy2, hy3⟩
      · exact qPair_false_of_ne hx2 hx3
      · rw [qPair_symm]; exact qPair_false_of_ne hy2 hy3
    rw [hp1, hp2]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hq i0 i2 (Or.inr ⟨fun e => h02 e.symm, fun e => h12 e.symm⟩) (Or.inl ⟨h02, h03⟩)
  · exact hq i0 i3 (Or.inr ⟨fun e => h03 e.symm, fun e => h13 e.symm⟩) (Or.inl ⟨h02, h03⟩)
  · exact hq i1 i2 (Or.inr ⟨fun e => h02 e.symm, fun e => h12 e.symm⟩) (Or.inl ⟨h12, h13⟩)
  · exact hq i1 i3 (Or.inr ⟨fun e => h03 e.symm, fun e => h13 e.symm⟩) (Or.inl ⟨h12, h13⟩)

private theorem sigma4_at_in {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    sigma4 i0 i1 i2 i3 i0 = true ∧
    sigma4 i0 i1 i2 i3 i1 = true ∧
    sigma4 i0 i1 i2 i3 i2 = true ∧
    sigma4 i0 i1 i2 i3 i3 = true := by
  dsimp [sigma4, vxor, unitVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [beqFin_self, (beqFin_false_iff i0 i1).mpr h01,
        (beqFin_false_iff i0 i2).mpr h02, (beqFin_false_iff i0 i3).mpr h03]; rfl
  · rw [(beqFin_false_iff i1 i0).mpr (fun e => h01 e.symm), beqFin_self,
        (beqFin_false_iff i1 i2).mpr h12, (beqFin_false_iff i1 i3).mpr h13]; rfl
  · rw [(beqFin_false_iff i2 i0).mpr (fun e => h02 e.symm),
        (beqFin_false_iff i2 i1).mpr (fun e => h12 e.symm),
        beqFin_self, (beqFin_false_iff i2 i3).mpr h23]; rfl
  · rw [(beqFin_false_iff i3 i0).mpr (fun e => h03 e.symm),
        (beqFin_false_iff i3 i1).mpr (fun e => h13 e.symm),
        (beqFin_false_iff i3 i2).mpr (fun e => h23 e.symm), beqFin_self]; rfl

private theorem sigma4_at_out {n : Nat} {i0 i1 i2 i3 x : Fin n}
    (h0 : x ≠ i0) (h1 : x ≠ i1) (h2 : x ≠ i2) (h3 : x ≠ i3) :
    sigma4 i0 i1 i2 i3 x = false := by
  dsimp [sigma4, vxor, unitVec]
  rw [(beqFin_false_iff x i0).mpr h0, (beqFin_false_iff x i1).mpr h1,
      (beqFin_false_iff x i2).mpr h2, (beqFin_false_iff x i3).mpr h3]; rfl

/-- Shared support lemma for rank-4 wedge22 vanishing on all outside 4-tuples:
    if Q1 = qRank4 i0 i1 i2 i3 and wedge22 Q1 Q2 = 0 on every distinct 4-tuple containing
    at least one index outside {i0, i1, i2, i3}, then Q2 is supported purely on {i0, i1, i2, i3}. -/
theorem rank4_support_of_wedge22_out {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Q2 : SymAlt2 n)
    (hw_out : ∀ a b c d, Distinct4 a b c d →
      (d ≠ i0 ∧ d ≠ i1 ∧ d ≠ i2 ∧ d ≠ i3) →
      wedge22 (qRank4 i0 i1 i2 i3) Q2.eval a b c d = false) :
    ∀ x y : Fin n,
      (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) → Q2.eval x y = false := by
  have hcr := qRank4_cross_false h02 h03 h12 h13
  have hi01 := qRank4_i0_i1 (i1 := i1) h02 h03
  have hi23 := qRank4_i2_i3 (i3 := i3) h02 h12
  -- First prove Q2.eval u x = false for u in {i0, i1, i2, i3} and x outside
  have hin : ∀ x : Fin n, (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) →
      Q2.eval i0 x = false ∧ Q2.eval i1 x = false ∧
      Q2.eval i2 x = false ∧ Q2.eval i3 x = false := by
    intro x ⟨hx0, hx1, hx2, hx3⟩
    have h_i2x : Q2.eval i2 x = false := by
      have h := hw_out i0 i1 i2 x
        ⟨h01, h02, fun e => hx0 e.symm, h12, fun e => hx1 e.symm, fun e => hx2 e.symm⟩
        ⟨hx0, hx1, hx2, hx3⟩
      dsimp [wedge22] at h
      rw [hi01, hcr.1, hcr.2.2.1,
          qRank4_symm i0 i1 i2 i3 i0 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i1 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i2 x, qRank4_false_of_out hx0 hx1 hx2 hx3] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
    have h_i3x : Q2.eval i3 x = false := by
      have h := hw_out i0 i1 i3 x
        ⟨h01, h03, fun e => hx0 e.symm, h13, fun e => hx1 e.symm, fun e => hx3 e.symm⟩
        ⟨hx0, hx1, hx2, hx3⟩
      dsimp [wedge22] at h
      rw [hi01, hcr.2.1, hcr.2.2.2,
          qRank4_symm i0 i1 i2 i3 i0 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i1 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i3 x, qRank4_false_of_out hx0 hx1 hx2 hx3] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
    have h_i0x : Q2.eval i0 x = false := by
      have h := hw_out i2 i3 i0 x
        ⟨h23, fun e => h02 e.symm, fun e => hx2 e.symm,
         fun e => h03 e.symm, fun e => hx3 e.symm, fun e => hx0 e.symm⟩
        ⟨hx0, hx1, hx2, hx3⟩
      dsimp [wedge22] at h
      rw [hi23, qRank4_symm i0 i1 i2 i3 i2 i0, hcr.1,
          qRank4_symm i0 i1 i2 i3 i3 i0, hcr.2.1,
          qRank4_symm i0 i1 i2 i3 i2 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i3 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i0 x, qRank4_false_of_out hx0 hx1 hx2 hx3] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
    have h_i1x : Q2.eval i1 x = false := by
      have h := hw_out i2 i3 i1 x
        ⟨h23, fun e => h12 e.symm, fun e => hx2 e.symm,
         fun e => h13 e.symm, fun e => hx3 e.symm, fun e => hx1 e.symm⟩
        ⟨hx0, hx1, hx2, hx3⟩
      dsimp [wedge22] at h
      rw [hi23, qRank4_symm i0 i1 i2 i3 i2 i1, hcr.2.2.1,
          qRank4_symm i0 i1 i2 i3 i3 i1, hcr.2.2.2,
          qRank4_symm i0 i1 i2 i3 i2 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i3 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
          qRank4_symm i0 i1 i2 i3 i1 x, qRank4_false_of_out hx0 hx1 hx2 hx3] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
    exact ⟨h_i0x, h_i1x, h_i2x, h_i3x⟩
  intro x y hx
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  have hxi := hin x ⟨hx0, hx1, hx2, hx3⟩
  by_cases hy0 : y = i0
  · subst hy0; rw [Q2.symm]; exact hxi.1
  · by_cases hy1 : y = i1
    · subst hy1; rw [Q2.symm]; exact hxi.2.1
    · by_cases hy2 : y = i2
      · subst hy2; rw [Q2.symm]; exact hxi.2.2.1
      · by_cases hy3 : y = i3
        · subst hy3; rw [Q2.symm]; exact hxi.2.2.2
        · by_cases hxy : x = y
          · subst hxy; exact Q2.diag x
          · have h := hw_out i0 i1 y x
              ⟨h01, fun e => hy0 e.symm, fun e => hx0 e.symm,
               fun e => hy1 e.symm, fun e => hx1 e.symm, fun e => hxy e.symm⟩
              ⟨hx0, hx1, hx2, hx3⟩
            dsimp [wedge22] at h
            rw [hi01,
                qRank4_symm i0 i1 i2 i3 i0 y, qRank4_false_of_out hy0 hy1 hy2 hy3,
                qRank4_symm i0 i1 i2 i3 i0 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
                qRank4_symm i0 i1 i2 i3 i1 y, qRank4_false_of_out hy0 hy1 hy2 hy3,
                qRank4_symm i0 i1 i2 i3 i1 x, qRank4_false_of_out hx0 hx1 hx2 hx3,
                qRank4_false_of_out hy0 hy1 hy2 hy3] at h
            simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
            rw [Q2.symm]; exact h

/-- Core rank-4 cubic-product identity for ANY Q2 supported on {i0, i1, i2, i3}:
    On every distinct triple (a, b, c),
    prodDeg3 (qRank4 i0 i1 i2 i3) Q2 a b c =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2 a b c)
          (xor (if Q2 i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c else false)
               (if Q2 i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) a b c else false)).
    Specializing Q2 i0 i1 = Q2 i2 i3 gives Universal Splitting (k = 2);
    specializing Q2 i0 i1 = true, Q2 i2 i3 = false gives the exact k = 2 degree-4 cancellation
    cubic tensor across ALL 16 cancelling forms (both Pf = 0 and Pf = 1)! -/
theorem rank4_supported_prodDeg3_master {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Q2 : SymAlt2 n)
    (hsupp : ∀ x y : Fin n, (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) → Q2.eval x y = false)
    (a b c : Fin n) (hdist : Distinct3 a b c) :
    prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval a b c =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval a b c)
          (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c else false)
               (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) a b c else false)) := by
  have hs := sigma4_at_in h01 h02 h03 h12 h13 h23
  have hcr := qRank4_cross_false h02 h03 h12 h13
  have hi01 := qRank4_i0_i1 (i1 := i1) h02 h03
  have hi23 := qRank4_i2_i3 (i3 := i3) h02 h12
  -- Helper: if any of x, y, z is outside {i0, i1, i2, i3}, both sides vanish!
  have hout_c : ∀ x y z : Fin n, (z ≠ i0 ∧ z ≠ i1 ∧ z ≠ i2 ∧ z ≠ i3) →
      prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval x y z =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval x y z)
            (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) x y z else false)
                 (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) x y z else false)) := by
    intro x y z ⟨hz0, hz1, hz2, hz3⟩
    have hq1_xz : qRank4 i0 i1 i2 i3 x z = false := by
      rw [qRank4_symm]; exact qRank4_false_of_out hz0 hz1 hz2 hz3
    have hq1_yz : qRank4 i0 i1 i2 i3 y z = false := by
      rw [qRank4_symm]; exact qRank4_false_of_out hz0 hz1 hz2 hz3
    have hq2_xz : Q2.eval x z = false := by
      rw [Q2.symm]; exact hsupp z x ⟨hz0, hz1, hz2, hz3⟩
    have hq2_yz : Q2.eval y z = false := by
      rw [Q2.symm]; exact hsupp z y ⟨hz0, hz1, hz2, hz3⟩
    have hp01_xz : qPair i0 i1 x z = false := by rw [qPair_symm]; exact qPair_false_of_ne hz0 hz1
    have hp01_yz : qPair i0 i1 y z = false := by rw [qPair_symm]; exact qPair_false_of_ne hz0 hz1
    have hp23_xz : qPair i2 i3 x z = false := by rw [qPair_symm]; exact qPair_false_of_ne hz2 hz3
    have hp23_yz : qPair i2 i3 y z = false := by rw [qPair_symm]; exact qPair_false_of_ne hz2 hz3
    have hsz : sigma4 i0 i1 i2 i3 z = false := sigma4_at_out hz0 hz1 hz2 hz3
    dsimp [prodDeg3, wedge12]
    rw [hq1_xz, hq1_yz, hq2_xz, hq2_yz, hp01_xz, hp01_yz, hp23_xz, hp23_yz, hsz]
    cases Q2.eval i0 i1 <;> cases Q2.eval i2 i3 <;>
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
  -- Helper: symmetry of the target equation under swapping (a, b) and (b, c)
  have hsym12 : ∀ x y z : Fin n,
      (prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval x y z =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval x y z)
            (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) x y z else false)
                 (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) x y z else false))) →
      (prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval y x z =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval y x z)
            (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) y x z else false)
                 (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) y x z else false))) := by
    intro x y z h
    rw [prodDeg3_sym12 _ _ (qRank4_symm i0 i1 i2 i3) Q2.symm y x z,
        wedge12_sym12 _ _ Q2.symm y x z,
        wedge12_sym12 _ _ (qPair_symm i0 i1) y x z,
        wedge12_sym12 _ _ (qPair_symm i2 i3) y x z]
    exact h
  have hsym23 : ∀ x y z : Fin n,
      (prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval x y z =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval x y z)
            (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) x y z else false)
                 (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) x y z else false))) →
      (prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval x z y =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval x z y)
            (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) x z y else false)
                 (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) x z y else false))) := by
    intro x y z h
    rw [prodDeg3_sym23 _ _ (qRank4_symm i0 i1 i2 i3) Q2.symm x z y,
        wedge12_sym23 _ _ Q2.symm x z y,
        wedge12_sym23 _ _ (qPair_symm i0 i1) x z y,
        wedge12_sym23 _ _ (qPair_symm i2 i3) x z y]
    exact h
  -- The 4 canonical unordered triples inside {i0, i1, i2, i3}
  have hp23_01 : qPair i2 i3 i0 i1 = false := qPair_false_of_ne h02 h03
  have hp23_02 : qPair i2 i3 i0 i2 = false := qPair_false_of_ne h02 h03
  have hp23_03 : qPair i2 i3 i0 i3 = false := qPair_false_of_ne h02 h03
  have hp23_12 : qPair i2 i3 i1 i2 = false := qPair_false_of_ne h12 h13
  have hp23_13 : qPair i2 i3 i1 i3 = false := qPair_false_of_ne h12 h13
  have hp01_23 : qPair i0 i1 i2 i3 = false := qPair_false_of_ne (fun e => h02 e.symm) (fun e => h12 e.symm)
  have hp01_02 : qPair i0 i1 i0 i2 = false := by rw [qPair_symm]; exact qPair_false_of_ne (fun e => h02 e.symm) (fun e => h12 e.symm)
  have hp01_12 : qPair i0 i1 i1 i2 = false := by rw [qPair_symm]; exact qPair_false_of_ne (fun e => h02 e.symm) (fun e => h12 e.symm)
  have hp01_03 : qPair i0 i1 i0 i3 = false := by rw [qPair_symm]; exact qPair_false_of_ne (fun e => h03 e.symm) (fun e => h13 e.symm)
  have hp01_13 : qPair i0 i1 i1 i3 = false := by rw [qPair_symm]; exact qPair_false_of_ne (fun e => h03 e.symm) (fun e => h13 e.symm)
  have h012 : prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval i0 i1 i2 =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval i0 i1 i2)
          (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) i0 i1 i2 else false)
               (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) i0 i1 i2 else false)) := by
    dsimp [prodDeg3, wedge12]
    rw [hi01, hcr.1, hcr.2.2.1, hs.1, hs.2.1, hs.2.2.1, qPair_self i0 i1,
        hp01_02, hp01_12, hp23_01, hp23_02, hp23_12]
    cases Q2.eval i0 i1 <;> cases Q2.eval i2 i3 <;> cases Q2.eval i0 i2 <;> cases Q2.eval i1 i2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  have h013 : prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval i0 i1 i3 =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval i0 i1 i3)
          (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) i0 i1 i3 else false)
               (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) i0 i1 i3 else false)) := by
    dsimp [prodDeg3, wedge12]
    rw [hi01, hcr.2.1, hcr.2.2.2, hs.1, hs.2.1, hs.2.2.2, qPair_self i0 i1,
        hp01_03, hp01_13, hp23_01, hp23_03, hp23_13]
    cases Q2.eval i0 i1 <;> cases Q2.eval i2 i3 <;> cases Q2.eval i0 i3 <;> cases Q2.eval i1 i3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  have h023 : prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval i0 i2 i3 =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval i0 i2 i3)
          (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) i0 i2 i3 else false)
               (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) i0 i2 i3 else false)) := by
    dsimp [prodDeg3, wedge12]
    rw [hi23, hcr.1, hcr.2.1, hs.1, hs.2.2.1, hs.2.2.2, qPair_self i2 i3,
        hp01_02, hp01_03, hp01_23, hp23_02, hp23_03]
    cases Q2.eval i0 i1 <;> cases Q2.eval i2 i3 <;> cases Q2.eval i0 i2 <;> cases Q2.eval i0 i3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  have h123 : prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval i1 i2 i3 =
      xor (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval i1 i2 i3)
          (xor (if Q2.eval i0 i1 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) i1 i2 i3 else false)
               (if Q2.eval i2 i3 then wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) i1 i2 i3 else false)) := by
    dsimp [prodDeg3, wedge12]
    rw [hi23, hcr.2.2.1, hcr.2.2.2, hs.2.1, hs.2.2.1, hs.2.2.2, qPair_self i2 i3,
        hp01_12, hp01_13, hp01_23, hp23_12, hp23_13]
    cases Q2.eval i0 i1 <;> cases Q2.eval i2 i3 <;> cases Q2.eval i1 i2 <;> cases Q2.eval i1 i3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  -- Dispatch on membership of a, b, c in {i0, i1, i2, i3}
  have mem4 : ∀ x : Fin n,
      (x = i0 ∨ x = i1 ∨ x = i2 ∨ x = i3) ∨ (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) := by
    intro x
    by_cases h0 : x = i0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : x = i1
      · exact Or.inl (Or.inr (Or.inl h1))
      · by_cases h2 : x = i2
        · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
        · by_cases h3 : x = i3
          · exact Or.inl (Or.inr (Or.inr (Or.inr h3)))
          · exact Or.inr ⟨h0, h1, h2, h3⟩
  rcases hdist with ⟨hab, hbc, hac⟩
  rcases mem4 c with hc | hcout
  · rcases mem4 b with hb | hbout
    · rcases mem4 a with ha | haout
      · -- All three in {i0, i1, i2, i3} and pairwise distinct (24 permutations of 4 triples)
        rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hab rfl)
        | exact False.elim (hbc rfl)
        | exact False.elim (hac rfl)
        | exact h012
        | exact h013
        | exact h023
        | exact h123
        | exact hsym12 _ _ _ h012
        | exact hsym23 _ _ _ h012
        | exact hsym12 _ _ _ (hsym23 _ _ _ h012)
        | exact hsym23 _ _ _ (hsym12 _ _ _ h012)
        | exact hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ h012))
        | exact hsym12 _ _ _ h013
        | exact hsym23 _ _ _ h013
        | exact hsym12 _ _ _ (hsym23 _ _ _ h013)
        | exact hsym23 _ _ _ (hsym12 _ _ _ h013)
        | exact hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ h013))
        | exact hsym12 _ _ _ h023
        | exact hsym23 _ _ _ h023
        | exact hsym12 _ _ _ (hsym23 _ _ _ h023)
        | exact hsym23 _ _ _ (hsym12 _ _ _ h023)
        | exact hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ h023))
        | exact hsym12 _ _ _ h123
        | exact hsym23 _ _ _ h123
        | exact hsym12 _ _ _ (hsym23 _ _ _ h123)
        | exact hsym23 _ _ _ (hsym12 _ _ _ h123)
        | exact hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ h123))
      · exact hsym12 _ _ _ (hsym23 _ _ _ (hout_c b c a haout))
    · exact hsym23 _ _ _ (hout_c a c b hbout)
  · exact hout_c a b c hcout

/-- Rank-4 (k = 2) Quadratic-Product Splitting (all n):
    If Q1 = qRank4 i0 i1 i2 i3 and Q1 ∧ Q2 = 0 on all distinct 4-tuples, then
    Q2 is supported on {i0, i1, i2, i3} with Q2 i0 i1 = Q2 i2 i3, and
    prodDeg3 Q1 Q2 = ell1 ∧ Q1 XOR sigma4 ∧ Q2 with ell1 = (if Q2 i0 i1 then sigma4 else 0). -/
theorem quad_split_rank4 {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Q2 : SymAlt2 n)
    (hw : ∀ a b c d, Distinct4 a b c d →
      wedge22 (qRank4 i0 i1 i2 i3) Q2.eval a b c d = false) :
    Q2.eval i0 i1 = Q2.eval i2 i3 ∧
    (∀ x y, (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) → Q2.eval x y = false) ∧
    (∀ a b c, Distinct3 a b c →
      prodDeg3 (qRank4 i0 i1 i2 i3) Q2.eval a b c =
        xor (wedge12 (if Q2.eval i0 i1 then sigma4 i0 i1 i2 i3 else vzero n)
              (qRank4 i0 i1 i2 i3) a b c)
            (wedge12 (sigma4 i0 i1 i2 i3) Q2.eval a b c)) := by
  have hcr := qRank4_cross_false h02 h03 h12 h13
  have hi01 := qRank4_i0_i1 (i1 := i1) h02 h03
  have hi23 := qRank4_i2_i3 (i3 := i3) h02 h12
  have heq : Q2.eval i0 i1 = Q2.eval i2 i3 := by
    have h := hw i0 i1 i2 i3 ⟨h01, h02, h03, h12, h13, h23⟩
    dsimp [wedge22] at h
    rw [hi01, hi23, hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2] at h
    cases h1 : Q2.eval i0 i1 <;> cases h2 : Q2.eval i2 i3 <;>
      rw [h1, h2] at h <;> first | rfl | cases h
  have hsupp := rank4_support_of_wedge22_out h01 h02 h03 h12 h13 h23 Q2
    (fun a b c d hd _ => hw a b c d hd)
  refine ⟨heq, hsupp, ?_⟩
  intro a b c hdist
  rw [rank4_supported_prodDeg3_master h01 h02 h03 h12 h13 h23 Q2 hsupp a b c hdist]
  rw [← heq]
  cases Q2.eval i0 i1 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, wedge12_zero_left, Bool.false_xor, Bool.xor_false]
  | true =>
      simp only [↓reduceIte]
      have hsplit : wedge12 (sigma4 i0 i1 i2 i3) (qRank4 i0 i1 i2 i3) a b c =
          xor (wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c)
              (wedge12 (sigma4 i0 i1 i2 i3) (qPair i2 i3) a b c) :=
        wedge12_vxor_Q (sigma4 i0 i1 i2 i3) (qPair i0 i1) (qPair i2 i3) a b c
      rw [hsplit]
      exact Bool.xor_comm _ _

/-- Rank >= 6 (k >= 3) Quadratic-Product Splitting (all n >= 2k):
    If Q1 = qDickson n k (k >= 3) and Q1 ∧ Q2 = 0 on all distinct 4-tuples, then
    Q2 is a scalar multiple of Q1 (Q2 in {0, Q1}), hence prodDeg3 Q1 Q2 = 0 identically! -/
theorem quad_split_rank_ge6 {n k : Nat} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (Q2 : SymAlt2 n)
    (hw : ∀ a b c d, Distinct4 a b c d →
      wedge22 (qDickson n k) Q2.eval a b c d = false) :
    (∀ a b : Fin n, Q2.eval a b = (Q2.eval ⟨0, by omega⟩ ⟨1, by omega⟩ && qDickson n k a b)) ∧
    (∀ a b c : Fin n, Distinct3 a b c → prodDeg3 (qDickson n k) Q2.eval a b c = false) := by
  -- Step 1: Any non-Dickson pair (u, v) has a disjoint block p in {0, 1, 2}, forcing Q2 u v = false
  have hnonblock : ∀ u v : Fin n, qDickson n k u v = false → Q2.eval u v = false := by
    intro u v huv
    by_cases heq : u = v
    · subst heq; exact Q2.diag u
    · -- Constructively pick a block p in {0, 1, 2} disjoint from {u.1 / 2, v.1 / 2}
      have hblock : ∃ p : Nat, p < 3 ∧ u.1 / 2 ≠ p ∧ v.1 / 2 ≠ p := by
        cases hu : u.1 / 2 with
        | zero =>
            cases hv : v.1 / 2 with
            | zero => exact ⟨1, by omega, (fun h => by cases h), (fun h => by cases h)⟩
            | succ v1 =>
                cases v1 with
                | zero => exact ⟨2, by omega, (fun h => by cases h), (fun h => by cases h)⟩
                | succ _ => exact ⟨1, by omega, (fun h => by cases h), (fun h => by cases h)⟩
        | succ u1 =>
            cases u1 with
            | zero =>
                cases hv : v.1 / 2 with
                | zero => exact ⟨2, by omega, (fun h => by cases h), (fun h => by cases h)⟩
                | succ _ => exact ⟨0, by omega, (fun h => by cases h), (fun h => by cases h)⟩
            | succ _ =>
                cases hv : v.1 / 2 with
                | zero => exact ⟨1, by omega, (fun h => by cases h), (fun h => by cases h)⟩
                | succ _ => exact ⟨0, by omega, (fun h => by cases h), (fun h => by cases h)⟩
      rcases hblock with ⟨p, hp, hup, hvp⟩
      let a : Fin n := ⟨2 * p, by omega⟩
      let b : Fin n := ⟨2 * p + 1, by omega⟩
      have hd4 : Distinct4 a b u v := by
        refine ⟨?_, ?_, ?_, ?_, ?_, heq⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
          dsimp [a, b] at hv <;> omega
      have h := hw a b u v hd4
      dsimp [wedge22] at h
      have hab_t : qDickson n k a b = true := qDickson_pair_true p (by omega) (by omega) (by omega)
      have hau : qDickson n k a u = false := qDickson_false_of_ne_block (by dsimp [a]; omega)
      have hav : qDickson n k a v = false := qDickson_false_of_ne_block (by dsimp [a]; omega)
      have hbu : qDickson n k b u = false := qDickson_false_of_ne_block (by dsimp [b]; omega)
      have hbv : qDickson n k b v = false := qDickson_false_of_ne_block (by dsimp [b]; omega)
      rw [hab_t, hau, hav, hbu, hbv, huv] at h
      simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at h
      exact h
  -- Step 2: All Dickson pairs (2p, 2p+1) share the same value Q2 0 1
  have hdiag_eq : ∀ p : Nat, (hp : p < k) →
      Q2.eval ⟨2 * p, by omega⟩ ⟨2 * p + 1, by omega⟩ =
        Q2.eval ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0; rfl
    · let a0 : Fin n := ⟨0, by omega⟩
      let a1 : Fin n := ⟨1, by omega⟩
      let b0 : Fin n := ⟨2 * p, by omega⟩
      let b1 : Fin n := ⟨2 * p + 1, by omega⟩
      have hd4 : Distinct4 a0 a1 b0 b1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have hv := congrArg Fin.val e <;>
          dsimp [a0, a1, b0, b1] at hv <;> omega
      have h := hw a0 a1 b0 b1 hd4
      dsimp [wedge22] at h
      have h01_t : qDickson n k a0 a1 = true := qDickson_pair_true 0 (by omega) (by omega) (by omega)
      have hp_t : qDickson n k b0 b1 = true := qDickson_pair_true p hp (by omega) (by omega)
      have h0b0 : qDickson n k a0 b0 = false := qDickson_false_of_ne_block (by dsimp [a0, b0]; omega)
      have h0b1 : qDickson n k a0 b1 = false := qDickson_false_of_ne_block (by dsimp [a0, b1]; omega)
      have h1b0 : qDickson n k a1 b0 = false := qDickson_false_of_ne_block (by dsimp [a1, b0]; omega)
      have h1b1 : qDickson n k a1 b1 = false := qDickson_false_of_ne_block (by dsimp [a1, b1]; omega)
      rw [h01_t, hp_t, h0b0, h0b1, h1b0, h1b1] at h
      cases hq1 : Q2.eval b0 b1 <;> cases hq0 : Q2.eval a0 a1 <;>
        rw [hq1, hq0] at h <;> first | rfl | cases h
  -- Step 3: Q2 = c_const && qDickson n k everywhere
  have hQ2 : ∀ a b : Fin n, Q2.eval a b = (Q2.eval ⟨0, by omega⟩ ⟨1, by omega⟩ && qDickson n k a b) := by
    intro a b
    cases hqd : qDickson n k a b with
    | false =>
        rw [Bool.and_false]
        exact hnonblock a b hqd
    | true =>
        rw [Bool.and_true]
        dsimp [qDickson] at hqd
        have hp := of_decide_eq_true hqd
        have hblk : a.1 / 2 < k := by omega
        by_cases haev : a.1 % 2 = 0
        · have ha_eq : a = ⟨2 * (a.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
          have hb_eq : b = ⟨2 * (a.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [congr (congrArg Q2.eval ha_eq) hb_eq]
          exact hdiag_eq (a.1 / 2) hblk
        · have ha_eq : a = ⟨2 * (a.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb_eq : b = ⟨2 * (a.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [congr (congrArg Q2.eval ha_eq) hb_eq, Q2.symm]
          exact hdiag_eq (a.1 / 2) hblk
  refine ⟨hQ2, ?_⟩
  -- Step 4: prodDeg3 vanishes because qDickson has unique partners!
  intro a b c ⟨hab, hbc, hac⟩
  dsimp [prodDeg3]
  rw [hQ2 a b, hQ2 a c, hQ2 b c]
  have hab_ac : (qDickson n k a b && qDickson n k a c) = false := by
    cases h1 : qDickson n k a b with
    | false => rfl
    | true =>
        cases h2 : qDickson n k a c with
        | false => rfl
        | true => exact False.elim (hbc (qDickson_unique_partner h1 h2))
  have hab_bc : (qDickson n k a b && qDickson n k b c) = false := by
    cases h1 : qDickson n k a b with
    | false => rfl
    | true =>
        cases h2 : qDickson n k b c with
        | false => rfl
        | true =>
            rw [qDickson_symm] at h1
            exact False.elim (hac (qDickson_unique_partner h1 h2))
  have hac_bc : (qDickson n k a c && qDickson n k b c) = false := by
    cases h1 : qDickson n k a c with
    | false => rfl
    | true =>
        cases h2 : qDickson n k b c with
        | false => rfl
        | true =>
            rw [qDickson_symm] at h1 h2
            exact False.elim (hab (qDickson_unique_partner h1 h2))
  cases qDickson n k a b <;> cases qDickson n k a c <;> cases qDickson n k b c <;>
    cases Q2.eval ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
    simp only [Bool.true_and, Bool.false_and] at hab_ac hab_bc hac_bc ⊢ <;>
    first | rfl | cases hab_ac | cases hab_bc | cases hac_bc

/-- Unified Universal Quadratic-Product Splitting Theorem (ALL n, ALL Dickson ranks k):
    For any k with 2k <= n and any SymAlt2 form Q2 with qDickson n k ∧ Q2 = 0 on distinct
    4-tuples, constructively produces (ell1, ell2) such that on every distinct triple (a, b, c),
    prodDeg3 (qDickson n k) Q2 = ell1 ∧ qDickson n k XOR ell2 ∧ Q2. -/
def quadSplitWitness {n : Nat} (k : Nat) (hkn : 2 * k ≤ n) (Q2 : SymAlt2 n) : Vec n × Vec n :=
  match k with
  | 0 => (vzero n, vzero n)
  | 1 => (splitEllRank2 ⟨0, by omega⟩ ⟨1, by omega⟩ Q2.eval, vzero n)
  | 2 =>
      let s := sigma4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      (if Q2.eval ⟨0, by omega⟩ ⟨1, by omega⟩ then s else vzero n, s)
  | _ + 3 => (vzero n, vzero n)

theorem quad_product_splitting_all_n {n : Nat} (k : Nat) (hkn : 2 * k ≤ n) (Q2 : SymAlt2 n)
    (hw : ∀ a b c d, Distinct4 a b c d →
      wedge22 (qDickson n k) Q2.eval a b c d = false) :
    let (ell1, ell2) := quadSplitWitness k hkn Q2
    ∀ a b c, Distinct3 a b c →
      prodDeg3 (qDickson n k) Q2.eval a b c =
        xor (wedge12 ell1 (qDickson n k) a b c) (wedge12 ell2 Q2.eval a b c) := by
  match k with
  | 0 =>
      dsimp [quadSplitWitness]
      intro a b c _
      dsimp [prodDeg3]
      rw [qDickson_zero, qDickson_zero, qDickson_zero, wedge12_zero_left, wedge12_zero_left]
      rfl
  | 1 =>
      dsimp [quadSplitWitness]
      have hq : ∀ x y, qDickson n 1 x y = qPair ⟨0, by omega⟩ ⟨1, by omega⟩ x y :=
        qDickson_one (by omega)
      have hw' : ∀ a b c d, Distinct4 a b c d →
          wedge22 (qPair ⟨0, by omega⟩ ⟨1, by omega⟩) Q2.eval a b c d = false := by
        intro a b c d hd
        have h := hw a b c d hd
        dsimp [wedge22] at h ⊢
        rw [← hq, ← hq, ← hq, ← hq, ← hq, ← hq]; exact h
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro e; have hv := congrArg Fin.val e; dsimp at hv; omega
      have hsp := (quad_split_rank2 h01 Q2 hw').2
      intro a b c hd
      rw [wedge12_zero_left, Bool.xor_false]
      have h := hsp a b c hd
      dsimp [prodDeg3, wedge12] at h ⊢
      rw [hq, hq, hq]; exact h
  | 2 =>
      dsimp [quadSplitWitness]
      have hq : ∀ x y, qDickson n 2 x y =
          qRank4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ x y :=
        qDickson_two (by omega)
      have hw' : ∀ a b c d, Distinct4 a b c d →
          wedge22 (qRank4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩) Q2.eval a b c d = false := by
        intro a b c d hd
        have h := hw a b c d hd
        dsimp [wedge22] at h ⊢
        rw [← hq, ← hq, ← hq, ← hq, ← hq, ← hq]; exact h
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h03 : (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h23 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hsp := (quad_split_rank4 h01 h02 h03 h12 h13 h23 Q2 hw').2.2
      intro a b c hd
      have h := hsp a b c hd
      dsimp [prodDeg3, wedge12] at h ⊢
      rw [hq, hq, hq]; exact h
  | m + 3 =>
      dsimp [quadSplitWitness]
      have hsp := (quad_split_rank_ge6 (k := m + 3) (by omega) hkn Q2 hw).2
      intro a b c hd
      rw [wedge12_zero_left, wedge12_zero_left, Bool.false_xor]
      exact hsp a b c hd

/-! ### 3. K_3-Parity Obstruction and Universal k = 2 Degree-4 Cancellation -/

/-- Exact integer identity behind degree-4 generation in 2*(u XOR v):
    2*(u XOR v) = 2*u + 2*v - 4*(u && v). -/
theorem two_mul_xor_int (u v : Bool) :
    2 * boolToInt (xor u v) = 2 * boolToInt u + 2 * boolToInt v - 4 * boolToInt (u && v) := by
  cases u <;> cases v <;> rfl

/-- Exact mod-8 degree-4 cancellation identity at k = 2 (witnessing 2(x0x1 ^ x2x3) + 4(x0x1)(x0x1 ^ x2x3) = 6 x0x1 + 2 x2x3 mod 8). -/
theorem k2_deg4_cancel_mod8 (u v : Bool) :
    (2 * boolToInt (xor u v) + 4 * boolToInt (u && xor u v)) % 8 =
      (6 * boolToInt u + 2 * boolToInt v) % 8 := by
  cases u <;> cases v <;> rfl

/-- K_3-Parity Obstruction (ALL n, ALL k >= 3):
    For any k >= 3 (2k <= n) and any SymAlt2 form Q1, it is IMPOSSIBLE for Q1 ∧ qDickson(k)
    to equal 1 on all three degree-4 pairs {0,1,2,3}, {0,1,4,5}, {2,3,4,5} (triangle parity!).
    Hence degree-4 cancellation in 2*g + 4*c*g forces symplectic rank 2k <= 4 (k in {0, 1, 2}). -/
theorem k3_parity_obstruction_all_n {n k : Nat} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (Q1 : SymAlt2 n) :
    ¬ (wedge22 Q1.eval (qDickson n k) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = true ∧
       wedge22 Q1.eval (qDickson n k) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ = true ∧
       wedge22 Q1.eval (qDickson n k) ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ = true) := by
  intro ⟨h0123, h0145, h2345⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let f4 : Fin n := ⟨4, by omega⟩
  let f5 : Fin n := ⟨5, by omega⟩
  have h01 : qDickson n k f0 f1 = true := qDickson_pair_true 0 (by omega) (by omega) (by omega)
  have h23 : qDickson n k f2 f3 = true := qDickson_pair_true 1 (by omega) (by omega) (by omega)
  have h45 : qDickson n k f4 f5 = true := qDickson_pair_true 2 (by omega) (by omega) (by omega)
  have hne : ∀ (a b : Fin n), a.1 / 2 ≠ b.1 / 2 → qDickson n k a b = false :=
    fun _ _ h => qDickson_false_of_ne_block h
  dsimp [wedge22] at h0123 h0145 h2345
  rw [h01, h23,
      hne f0 f2 (by dsimp [f0, f2]; omega), hne f0 f3 (by dsimp [f0, f3]; omega),
      hne f1 f2 (by dsimp [f1, f2]; omega), hne f1 f3 (by dsimp [f1, f3]; omega)] at h0123
  rw [h01, h45,
      hne f0 f4 (by dsimp [f0, f4]; omega), hne f0 f5 (by dsimp [f0, f5]; omega),
      hne f1 f4 (by dsimp [f1, f4]; omega), hne f1 f5 (by dsimp [f1, f5]; omega)] at h0145
  rw [h23, h45,
      hne f2 f4 (by dsimp [f2, f4]; omega), hne f2 f5 (by dsimp [f2, f5]; omega),
      hne f3 f4 (by dsimp [f3, f4]; omega), hne f3 f5 (by dsimp [f3, f5]; omega)] at h2345
  cases hc01 : Q1.eval f0 f1 <;> cases hc23 : Q1.eval f2 f3 <;> cases hc45 : Q1.eval f4 f5 <;>
    rw [hc01, hc23] at h0123 <;> rw [hc01, hc45] at h0145 <;> rw [hc23, hc45] at h2345 <;>
    simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at h0123 h0145 h2345 <;>
    first | exact Bool.noConfusion h0123 | exact Bool.noConfusion h0145 | exact Bool.noConfusion h2345

/-- Universal k = 2 Degree-4 Cancellation Structure Theorem (ALL n >= 4):
    If Q1 cancels the single degree-4 term of 2*(x_{i0}x_{i1} XOR x_{i2}x_{i3}) (i.e.
    wedge22 qRank4 Q1 = 1 on (i0,i1,i2,i3) and = 0 on all other distinct 4-tuples), then:
    1. Q1 is supported purely on {i0, i1, i2, i3};
    2. Q1 i0 i1 = !(Q1 i2 i3) (exactly one diagonal bit is 1);
    3. When Q1 i0 i1 = true (WLOG by swapping {i0,i1} <-> {i2,i3}), for EVERY distinct (a, b, c),
       prodDeg3 (qRank4 i0 i1 i2 i3) Q1 a b c =
         xor (wedge12 (sigma4 i0 i1 i2 i3) Q1 a b c)
             (wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c).
    Covers ALL 16 cancelling forms (both Pfaffian = 0 and Pfaffian = 1 orbits simultaneously)! -/
theorem k2_deg4_cancel_cubic_all_n {n : Nat} {i0 i1 i2 i3 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Q1 : SymAlt2 n)
    (hcanc : wedge22 (qRank4 i0 i1 i2 i3) Q1.eval i0 i1 i2 i3 = true)
    (hw_out : ∀ a b c d, Distinct4 a b c d →
      (d ≠ i0 ∧ d ≠ i1 ∧ d ≠ i2 ∧ d ≠ i3) →
      wedge22 (qRank4 i0 i1 i2 i3) Q1.eval a b c d = false) :
    (∀ x y, (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 ∧ x ≠ i3) → Q1.eval x y = false) ∧
    (Q1.eval i0 i1 = !(Q1.eval i2 i3)) ∧
    (Q1.eval i0 i1 = true → ∀ a b c, Distinct3 a b c →
      prodDeg3 (qRank4 i0 i1 i2 i3) Q1.eval a b c =
        xor (wedge12 (sigma4 i0 i1 i2 i3) Q1.eval a b c)
            (wedge12 (sigma4 i0 i1 i2 i3) (qPair i0 i1) a b c)) := by
  have hsupp := rank4_support_of_wedge22_out h01 h02 h03 h12 h13 h23 Q1 hw_out
  have hcr := qRank4_cross_false h02 h03 h12 h13
  have hi01 := qRank4_i0_i1 (i1 := i1) h02 h03
  have hi23 := qRank4_i2_i3 (i3 := i3) h02 h12
  have hopp : Q1.eval i0 i1 = !(Q1.eval i2 i3) := by
    dsimp [wedge22] at hcanc
    rw [hi01, hi23, hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2] at hcanc
    cases h1 : Q1.eval i0 i1 <;> cases h2 : Q1.eval i2 i3 <;>
      rw [h1, h2] at hcanc <;> first | rfl | cases hcanc
  refine ⟨hsupp, hopp, ?_⟩
  intro ht a b c hdist
  have hf : Q1.eval i2 i3 = false := by
    cases h2 : Q1.eval i2 i3 <;> rw [h2, ht] at hopp <;> first | rfl | cases hopp
  rw [rank4_supported_prodDeg3_master h01 h02 h03 h12 h13 h23 Q1 hsupp a b c hdist]
  rw [ht, hf]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

/-! ### 4. Exact All-n Case-3 Hybrid-Switch Splice -/

/-- Star quadratic form x_{i0} * <m, x> on Fin n (off-diagonal part). -/
def qStar {n : Nat} (i0 : Fin n) (m : Vec n) (a b : Fin n) : Bool :=
  (beqFin a i0 && m b) || (beqFin b i0 && m a)

/-- Full order-2 moment of a parity set with M_1 = e_{i0} and off-diagonal Q = x_{i0} * m:
    on the diagonal a = b it equals (unitVec n i0) a, off-diagonal it equals qStar i0 m a b. -/
def qStarDiag {n : Nat} (i0 : Fin n) (m : Vec n) (a b : Fin n) : Bool :=
  if beqFin a b then beqFin a i0 else qStar i0 m a b

/-- Exact quadratic moment Q(gamma) of Case-3 hybrid-switch phase gamma(x). -/
def case3GammaQ {n : Nat} (i0 : Fin n) (m2 l1 l2 : Vec n) (a b : Fin n) : Bool :=
  if beqFin a b then false else qStar i0 (vxor m2 (vxor l2 l1)) a b

/-- Exact cubic moment T(gamma) of Case-3 hybrid-switch phase gamma(x) on distinct (a, b, c):
    supported on triples containing i0, where T_{i0, j, k}(gamma) =
    (m1 ∧ (m2 XOR l2))_{jk} XOR (l1 ∧ l2)_{jk} XOR ((m2 XOR l2 XOR l1)_j && (m2 XOR l2 XOR l1)_k). -/
def case3PairCoeff {n : Nat} (m1 m2 l1 l2 : Vec n) (j k : Fin n) : Bool :=
  let u := vxor m2 l2
  let w := vxor u l1
  xor (xor (m1 j && u k) (m1 k && u j))
      (xor (xor (l1 j && l2 k) (l1 k && l2 j))
           (w j && w k))

def case3GammaT {n : Nat} (i0 : Fin n) (m1 m2 l1 l2 : Vec n) (a b c : Fin n) : Bool :=
  if beqFin a i0 then case3PairCoeff m1 m2 l1 l2 b c
  else if beqFin b i0 then case3PairCoeff m1 m2 l1 l2 a c
  else if beqFin c i0 then case3PairCoeff m1 m2 l1 l2 a b
  else false

/-- Constructive All-n Case-3 Hybrid-Switch Splice:
    S_case3 = S2 ++ S3^{⊕ l1} ++ S4^{⊕ (m2 XOR l2)} (exact size |S2| + |S3| + |S4|). -/
def case3Splice {n : Nat} (S2 S3 S4 : List (Vec n)) (l1 m2 l2 : Vec n) : List (Vec n) :=
  S2 ++ shiftList l1 S3 ++ shiftList (vxor m2 l2) S4

private theorem case3_shift_moment3_star {n : Nat} (i0 : Fin n) (m v : Vec n)
    (hm0 : m i0 = false) (hv0 : v i0 = false) (S : List (Vec n))
    (heven : S.length % 2 = 0)
    (hm1 : ∀ a, moment1 S a = unitVec n i0 a)
    (hm2 : ∀ a b, moment2 S a b = qStarDiag i0 m a b)
    (a b c : Fin n) (hdist : Distinct3 a b c) :
    moment3 (shiftList v S) a b c =
      xor (moment3 S a b c)
          (if beqFin a i0 then xor (xor (v b && m c) (v c && m b)) (v b && v c)
           else if beqFin b i0 then xor (xor (v a && m c) (v c && m a)) (v a && v c)
           else if beqFin c i0 then xor (xor (v a && m b) (v b && m a)) (v a && v b)
           else false) := by
  rcases hdist with ⟨hab, hbc, hac⟩
  rw [moment3_shift, oddBool_even heven]
  rw [hm1 a, hm1 b, hm1 c, hm2 b c, hm2 a c, hm2 a b]
  dsimp [unitVec, qStarDiag, qStar]
  rw [(beqFin_false_iff b c).mpr hbc,
      (beqFin_false_iff a c).mpr hac,
      (beqFin_false_iff a b).mpr hab]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false]
  cases ha0 : beqFin a i0 with
  | true =>
      have ha : a = i0 := (beqFin_true_iff a i0).mp ha0
      subst ha
      have hb0 : beqFin b a = false := (beqFin_false_iff b a).mpr (fun e => hab e.symm)
      have hc0 : beqFin c a = false := (beqFin_false_iff c a).mpr (fun e => hac e.symm)
      rw [hb0, hc0, hv0]
      simp only [↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
                 Bool.or_false, Bool.false_xor]
      rw [Bool.xor_assoc]
  | false =>
      cases hb0 : beqFin b i0 with
      | true =>
          have hb : b = i0 := (beqFin_true_iff b i0).mp hb0
          subst hb
          have hc0 : beqFin c b = false := (beqFin_false_iff c b).mpr (fun e => hbc e.symm)
          rw [hc0, hv0]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
                     Bool.false_or, Bool.or_false, Bool.false_xor, Bool.xor_false]
          rw [Bool.xor_assoc]
      | false =>
          cases hc0 : beqFin c i0 with
          | true =>
              have hc : c = i0 := (beqFin_true_iff c i0).mp hc0
              subst hc
              rw [hv0]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
                         Bool.false_or, Bool.or_false, Bool.false_xor, Bool.xor_false]
              rw [Bool.xor_assoc]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.false_or,
                         Bool.xor_false]

private theorem case3_pair_algebra_step (m1j m1k u_j u_k l1j l1k l2j l2k : Bool) :
    xor (xor (xor (l1j && xor u_k l2k) (l1k && xor u_j l2j)) (l1j && l1k))
        (xor (xor (u_j && xor m1k u_k) (u_k && xor m1j u_j)) (u_j && u_k)) =
    xor (xor (m1j && u_k) (m1k && u_j))
        (xor (xor (l1j && l2k) (l1k && l2j))
             (xor u_j l1j && xor u_k l1k)) := by
  have h1 : ∀ a b c d : Bool,
      xor (c && xor b d) (d && xor a c) = xor (a && d) (b && c) := by decide
  have h2 : ∀ u_j u_k l1j l1k l2j l2k : Bool,
      xor (l1j && xor u_k l2k) (l1k && xor u_j l2j) =
        xor (xor (l1j && u_k) (l1k && u_j)) (xor (l1j && l2k) (l1k && l2j)) := by decide
  have h3 : ∀ u_j u_k l1j l1k : Bool,
      (xor u_j l1j && xor u_k l1k) =
        xor (u_j && u_k) (xor (l1j && l1k) (xor (l1j && u_k) (l1k && u_j))) := by decide
  rw [h1 m1j m1k u_j u_k, h2 u_j u_k l1j l1k l2j l2k, h3 u_j u_k l1j l1k]
  have h4 : ∀ a b c d e : Bool,
      xor (xor (xor a b) c) (xor d e) = xor d (xor b (xor e (xor c a))) := by decide
  exact h4 _ _ _ _ _

private theorem case3_pair_algebra (m1j m1k m2j m2k l1j l1k l2j l2k : Bool) :
    xor (xor (xor (l1j && m2k) (l1k && m2j)) (l1j && l1k))
        (xor (xor (xor m2j l2j && xor m1k (xor m2k l2k))
                  (xor m2k l2k && xor m1j (xor m2j l2j)))
             (xor m2j l2j && xor m2k l2k)) =
    xor (xor (m1j && xor m2k l2k) (m1k && xor m2j l2j))
        (xor (xor (l1j && l2k) (l1k && l2j))
             (xor (xor m2j l2j) l1j && xor (xor m2k l2k) l1k)) := by
  have hstep := case3_pair_algebra_step m1j m1k (xor m2j l2j) (xor m2k l2k) l1j l1k l2j l2k
  have hm2j : xor (xor m2j l2j) l2j = m2j := by cases m2j <;> cases l2j <;> rfl
  have hm2k : xor (xor m2k l2k) l2k = m2k := by cases m2k <;> cases l2k <;> rfl
  rw [hm2j, hm2k] at hstep
  exact hstep

/-- Theorem (Exact All-n Case-3 Hybrid-Switch Splice, Zero Parity Overhead):
    For ALL n, ANY index i0 : Fin n, ANY linear vectors m1, m2, l1, l2 with bit i0 = false,
    and ANY even-length parity lists S2, S3, S4 realizing the Case-3 M_1 and M_2 constraints:
    case3Splice S2 S3 S4 l1 m2 l2 has exact length |S2| + |S3| + |S4| (even) and matches
    M_1(kappa), M_2(kappa), and M_3(kappa) identically across all indices! -/
theorem case3_splice_all_n {n : Nat} (i0 : Fin n) (m1 m2 l1 l2 : Vec n)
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
    Sc.length % 2 = 0 ∧
    (∀ a, moment1 Sc a = xor (moment1 S2 a) (xor (moment1 S3 a) (moment1 S4 a))) ∧
    (∀ a b, moment2 Sc a b =
      xor (moment2 S2 a b) (xor (moment2 S3 a b) (xor (moment2 S4 a b) (case3GammaQ i0 m2 l1 l2 a b)))) ∧
    (∀ a b c, Distinct3 a b c →
      moment3 Sc a b c =
        xor (moment3 S2 a b c)
            (xor (moment3 S3 a b c)
                 (xor (moment3 S4 a b c) (case3GammaT i0 m1 m2 l1 l2 a b c)))) := by
  have _ := hm1_0
  dsimp [case3Splice]
  have hlen : (S2 ++ shiftList l1 S3 ++ shiftList (vxor m2 l2) S4).length =
      S2.length + S3.length + S4.length := by
    rw [List.length_append, List.length_append, shiftList_length, shiftList_length]
  refine ⟨hlen, by omega, ?_, ?_, ?_⟩
  · intro a
    rw [moment1_append, moment1_append,
        moment1_shift_even l1 S3 hev3 a,
        moment1_shift_even (vxor m2 l2) S4 hev4 a, Bool.xor_assoc]
  · intro a b
    rw [moment2_append, moment2_append,
        moment2_shift_even l1 S3 hev3 a b,
        moment2_shift_even (vxor m2 l2) S4 hev4 a b,
        h1_3 a, h1_3 b, h1_4 a, h1_4 b, h2_2 a b, h2_3 a b, h2_4 a b]
    by_cases hab : a = b
    · subst hab
      dsimp [qStarDiag, case3GammaQ, unitVec]
      rw [beqFin_self]
      simp only [ite_true, Bool.xor_false]
      cases l1 a <;> cases vxor m2 l2 a <;> cases beqFin a i0 <;> rfl
    · dsimp [qStarDiag, case3GammaQ, qStar, unitVec, vxor]
      rw [(beqFin_false_iff a b).mpr hab]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hba : (beqFin a i0 && beqFin b i0) = false := by
        cases ha : beqFin a i0 with
        | false => rfl
        | true =>
            have h1 : a = i0 := (beqFin_true_iff a i0).mp ha
            subst h1
            exact (beqFin_false_iff b a).mpr (fun e => hab e.symm)
      rw [Bool.xor_assoc]
      -- Use case3_m2_algebra when a != b (at most one of beqFin a i0, beqFin b i0 is true)
      cases ha : beqFin a i0 <;> cases hb : beqFin b i0
      · simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_xor]
      · simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
                   Bool.false_or, Bool.xor_false]
        cases m1 a <;> cases m2 a <;> cases l1 a <;> cases l2 a <;> rfl
      · simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
                   Bool.or_false, Bool.false_xor]
        cases m1 b <;> cases m2 b <;> cases l1 b <;> cases l2 b <;> rfl
      · rw [ha, hb] at hba; cases hba
  · intro a b c hdist
    have h4_0 : (vxor m1 (vxor m2 l2)) i0 = false := by
      dsimp [vxor]; rw [hm1_0, hm2_0, hl2_0]; rfl
    have hv4_0 : (vxor m2 l2) i0 = false := by
      dsimp [vxor]; rw [hm2_0, hl2_0]; rfl
    rw [moment3_append, moment3_append,
        case3_shift_moment3_star i0 m2 l1 hm2_0 hl1_0 S3 hev3 h1_3 h2_3 a b c hdist,
        case3_shift_moment3_star i0 (vxor m1 (vxor m2 l2)) (vxor m2 l2) h4_0 hv4_0 S4 hev4 h1_4 h2_4 a b c hdist]
    have hre : ∀ s2 s3 s4 d3 d4 : Bool,
        xor (xor s2 (xor s3 d3)) (xor s4 d4) =
          xor s2 (xor s3 (xor s4 (xor d3 d4))) := by decide
    rw [hre]
    congr 1; congr 1; congr 1
    dsimp [case3GammaT, case3PairCoeff, vxor]
    cases beqFin a i0 with
    | true =>
        simp only [↓reduceIte]
        exact case3_pair_algebra (m1 b) (m1 c) (m2 b) (m2 c) (l1 b) (l1 c) (l2 b) (l2 c)
    | false =>
        cases beqFin b i0 with
        | true =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact case3_pair_algebra (m1 a) (m1 c) (m2 a) (m2 c) (l1 a) (l1 c) (l2 a) (l2 c)
        | false =>
            cases beqFin c i0 with
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact case3_pair_algebra (m1 a) (m1 b) (m2 a) (m2 b) (l1 a) (l1 b) (l2 a) (l2 b)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- Exact 64-assignment mod-8 identity for the nonconstant-affine branch of (4, 1) Case 1/2:
    with `g = l XOR (x && m)`, `L = l XOR m`, and `c = (x && h) XOR (m && j) XOR c0`,
    `(2*x + 4*c)*g = (2*x + 4*c)*L + 4*g*(j XOR c0) + 4*(m XOR l)*(j XOR c0) (mod 8)`,
    where the final term is a diagonal Clifford! -/
theorem h4_nonconstant_affine_mod8_id (x l m h j c0 : Bool) :
    let g := xor l (x && m)
    let L := xor l m
    let c := xor (x && h) (xor (m && j) c0)
    let bx : Fin 8 := if x then 1 else 0
    let bg : Fin 8 := if g then 1 else 0
    let bL : Fin 8 := if L then 1 else 0
    let bc : Fin 8 := if c then 1 else 0
    let bjc : Fin 8 := if xor j c0 then 1 else 0
    let bml : Fin 8 := if xor m l then 1 else 0
    (2 * bx + 4 * bc) * bg =
      (2 * bx + 4 * bc) * bL + 4 * bg * bjc + 4 * bml * bjc := by
  revert x l m h j c0; decide

/-- Exact 64-assignment mod-8 identity for the (0, alpha_1, alpha_2) Case-3 hybrid-switch splice:
    with `c1 = (!x0 && u1) XOR l1`, `c2 = (x0 && u2) XOR l2`, `al1 = u1 XOR l1`, `al2 = u2 XOR l2`,
    `al1 * theta2 + al2 * theta3 - gamma = 4 * al2 * (al1 XOR b) (mod 8)` (Clifford!). -/
theorem h4_hybrid_switch_mod8_id (x0 u1 l1 u2 l2 b : Bool) :
    let c1 := xor (!x0 && u1) l1
    let c2 := xor (x0 && u2) l2
    let al1 := xor u1 l1
    let al2 := xor u2 l2
    let bx0 : Fin 8 := if x0 then 1 else 0
    let bnx0 : Fin 8 := if x0 then 0 else 1
    let bc1 : Fin 8 := if c1 then 1 else 0
    let bc2 : Fin 8 := if c2 then 1 else 0
    let bal1 : Fin 8 := if al1 then 1 else 0
    let bal2 : Fin 8 := if al2 then 1 else 0
    let th2 : Fin 8 := 2 * bnx0 + 4 * bc2
    let th3 : Fin 8 := 2 * bx0 + 4 * (if xor c1 (xor (x0 && !c2) b) then 1 else 0)
    let gam : Fin 8 := 2 * bnx0 * bc1 + 2 * bx0 * bc2 + 4 * bc1 * bc2
    let bab : Fin 8 := if xor al1 b then 1 else 0
    bal1 * th2 + bal2 * th3 - gam = 4 * bal2 * bab := by
  revert x0 u1 l1 u2 l2 b; decide

end SeamIsotropy
