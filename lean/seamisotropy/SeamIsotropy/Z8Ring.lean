/-!
Exact choice-free arithmetic over `Z[zeta_8] = Z[w] / (w^4 + 1)`, all-`N` unit-sum rigidity
on the even- and odd-Hadamard lines, and exact classification of 1-qubit unscaled
transfer-matrix chains at `(h, rho_G) = (2, 1), (3, 1), (4, 1)`.

Pure core Lean 4 only (no mathlib; constructive kernel proofs strictly within [propext, Quot.sound]).
-/

namespace SeamIsotropy

/-- Exact element `a0 + a1*w + a2*w^2 + a3*w^3` of `Z[zeta_8]` with `w^4 = -1`. -/
structure Z8 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

namespace Z8

theorem mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    Z8.mk a0 a1 a2 a3 = Z8.mk b0 b1 b2 b3 := by
  subst h0; subst h1; subst h2; subst h3; rfl

def zero : Z8 := ⟨0, 0, 0, 0⟩
def one : Z8 := ⟨1, 0, 0, 0⟩
def omega : Z8 := ⟨0, 1, 0, 0⟩
def sqrt2 : Z8 := ⟨0, 1, 0, -1⟩
def ofInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩

def neg (x : Z8) : Z8 := ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩

def add (x y : Z8) : Z8 :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

def sub (x y : Z8) : Z8 :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

def scaleInt (k : Int) (x : Z8) : Z8 :=
  ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3⟩

def mul (x y : Z8) : Z8 :=
  ⟨x.a0 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 - x.a3 * y.a1,
   x.a0 * y.a1 + x.a1 * y.a0 - x.a2 * y.a3 - x.a3 * y.a2,
   x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 - x.a3 * y.a3,
   x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0⟩

def conj (x : Z8) : Z8 :=
  ⟨x.a0, -x.a3, -x.a2, -x.a1⟩

def normSq (x : Z8) : Z8 := mul x (conj x)

def omegaPow (k : Fin 8) : Z8 :=
  match k.val with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 0⟩
  | 6 => ⟨0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, -1⟩

def mulOmega (k : Fin 8) (x : Z8) : Z8 :=
  match k.val with
  | 0 => x
  | 1 => ⟨-x.a3, x.a0, x.a1, x.a2⟩
  | 2 => ⟨-x.a2, -x.a3, x.a0, x.a1⟩
  | 3 => ⟨-x.a1, -x.a2, -x.a3, x.a0⟩
  | 4 => ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
  | 5 => ⟨x.a3, -x.a0, -x.a1, -x.a2⟩
  | 6 => ⟨x.a2, x.a3, -x.a0, -x.a1⟩
  | _ => ⟨x.a1, x.a2, x.a3, -x.a0⟩

theorem add_comm (x y : Z8) : add x y = add y x := by
  cases x; cases y; simp only [add]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem add_assoc (x y z : Z8) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem zero_add (x : Z8) : add zero x = x := by
  cases x; simp only [add, zero]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem add_zero (x : Z8) : add x zero = x := by
  cases x; simp only [add, zero]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem add_neg_self (x : Z8) : add x (neg x) = zero := by
  cases x; simp only [add, neg, zero]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem mul_comm (x y : Z8) : mul x y = mul y x := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [mul]
  refine mk_eq ?_ ?_ ?_ ?_
  · rw [Int.mul_comm a0 b0, Int.mul_comm a1 b3, Int.mul_comm a2 b2, Int.mul_comm a3 b1]; omega
  · rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.mul_comm a2 b3, Int.mul_comm a3 b2]; omega
  · rw [Int.mul_comm a0 b2, Int.mul_comm a1 b1, Int.mul_comm a2 b0, Int.mul_comm a3 b3]; omega
  · rw [Int.mul_comm a0 b3, Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.mul_comm a3 b0]; omega

theorem mul_assoc (x y z : Z8) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  cases z with | mk c0 c1 c2 c3 =>
  simp only [mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem one_mul (x : Z8) : mul one x = x := by
  cases x; simp [mul, one]

theorem mul_one (x : Z8) : mul x one = x := by
  rw [mul_comm, one_mul]

theorem mul_zero (x : Z8) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem zero_mul (x : Z8) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem mul_add (x y z : Z8) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  cases z with | mk c0 c1 c2 c3 =>
  simp only [mul, add, Int.mul_add]
  exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem add_mul (x y z : Z8) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem scaleInt_eq_mul_ofInt (k : Int) (x : Z8) : scaleInt k x = mul (ofInt k) x := by
  cases x; simp only [scaleInt, mul, ofInt]; exact mk_eq (by omega) (by omega) (by omega) (by omega)

theorem omega_pow4 : mul (mul (mul omega omega) omega) omega = neg one := by
  decide

theorem sqrt2_sq : mul sqrt2 sqrt2 = ofInt 2 := by
  decide

theorem pi_mul_cofactor : mul (sub one omega) ⟨1, 1, 1, 1⟩ = ofInt 2 := by
  decide

theorem mulOmega_eq_mul (k : Fin 8) (x : Z8) : mulOmega k x = mul (omegaPow k) x := by
  rcases k with ⟨kv, hkv⟩
  cases x
  have h : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [mulOmega, omegaPow, mul])

theorem omegaPow_add (a b : Fin 8) : omegaPow (a + b) = mul (omegaPow a) (omegaPow b) := by
  revert a b; decide

theorem omegaPow_normSq (k : Fin 8) : normSq (omegaPow k) = one := by
  revert k; decide

theorem omegaPow_conj (k : Fin 8) : conj (omegaPow k) = omegaPow (-k) := by
  revert k; decide

theorem omegaPow_mul_inv (k : Fin 8) : mul (omegaPow (-k)) (omegaPow k) = one := by
  revert k; decide

theorem omegaPow_inv_mul (k : Fin 8) : mul (omegaPow k) (omegaPow (-k)) = one := by
  revert k; decide

theorem mul_omegaPow_cancel (c : Fin 8) (x : Z8) :
    mul (omegaPow (-c)) (mul (omegaPow c) x) = x := by
  rw [← mul_assoc, omegaPow_mul_inv, one_mul]

theorem mul_omegaPow_cancel_rev (c : Fin 8) (x : Z8) :
    mul (omegaPow c) (mul (omegaPow (-c)) x) = x := by
  rw [← mul_assoc, omegaPow_inv_mul, one_mul]

theorem scaleInt_mul_omegaPow (n : Int) (c : Fin 8) :
    mul (omegaPow (-c)) (scaleInt n (omegaPow c)) = ofInt n := by
  rw [scaleInt_eq_mul_ofInt, ← mul_assoc, mul_comm (omegaPow (-c)) (ofInt n),
      mul_assoc, omegaPow_mul_inv, mul_one]

theorem mul_scaleInt_sqrt2_omegaPow (n : Int) (c : Fin 8) :
    mul (omegaPow (-c)) (mul (scaleInt n sqrt2) (omegaPow c)) = scaleInt n sqrt2 := by
  rw [mul_comm (scaleInt n sqrt2) (omegaPow c), mul_omegaPow_cancel]

/-! ### All-`N` Unit-Sum Rigidity on the Even- and Odd-Hadamard Lines -/

/-- Sum of `omega^{k}` over a list of exponents `k : Fin 8`. -/
def sumOmega : List (Fin 8) → Z8
  | [] => zero
  | k :: ks => add (omegaPow k) (sumOmega ks)

theorem mul_omegaPow_sumOmega (c : Fin 8) (ks : List (Fin 8)) :
    mul (omegaPow c) (sumOmega ks) = sumOmega (ks.map (fun k => c + k)) := by
  induction ks with
  | nil => simp [sumOmega, mul_zero]
  | cons k ks ih =>
    simp only [sumOmega, List.map, mul_add, ih, omegaPow_add]

theorem omegaPow_a0_le_one (k : Fin 8) : (omegaPow k).a0 ≤ 1 := by
  revert k; decide

theorem omegaPow_a0_eq_one_iff (k : Fin 8) : (omegaPow k).a0 = 1 ↔ k = 0 := by
  revert k; decide

theorem sumOmega_a0_le_len (ks : List (Fin 8)) : (sumOmega ks).a0 ≤ (ks.length : Int) := by
  induction ks with
  | nil => exact Int.le_refl 0
  | cons k ks ih =>
    simp only [sumOmega, add, List.length_cons]
    have hk := omegaPow_a0_le_one k
    omega

theorem sumOmega_eq_ofInt_len_iff (ks : List (Fin 8)) :
    sumOmega ks = ofInt (ks.length : Int) ↔ ∀ k ∈ ks, k = 0 := by
  constructor
  · intro h
    have ha0 : (sumOmega ks).a0 = (ks.length : Int) := by rw [h]; rfl
    clear h
    induction ks with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      simp only [sumOmega, add, List.length_cons] at ha0
      have hx := omegaPow_a0_le_one x
      have hxs := sumOmega_a0_le_len xs
      have hx1 : (omegaPow x).a0 = 1 := by omega
      have hxs1 : (sumOmega xs).a0 = (xs.length : Int) := by omega
      have hx0 : x = 0 := (omegaPow_a0_eq_one_iff x).mp hx1
      intro k hk
      cases hk with
      | head => exact hx0
      | tail _ hmem => exact ih hxs1 k hmem
  · intro h
    induction ks with
    | nil => rfl
    | cons x xs ih =>
      have hx0 : x = 0 := h x (List.Mem.head xs)
      have hxs : ∀ k ∈ xs, k = 0 := fun k hk => h k (List.Mem.tail x hk)
      rw [sumOmega, hx0, ih hxs]
      have h0 : omegaPow 0 = one := rfl
      rw [h0]
      simp only [one, ofInt, add, List.length_cons]
      exact mk_eq (by omega) (by omega) (by omega) (by omega)

/-- **Even-Hadamard Line All-`N` Rigidity** (powers Mazumder Cor. 27 / `rho_G = h/2`):
    `sum_{k in ks} omega^k = |ks| * omega^c` iff every exponent in `ks` equals `c`. -/
theorem even_line_unit_sum_rigidity (ks : List (Fin 8)) (c : Fin 8) :
    sumOmega ks = scaleInt (ks.length : Int) (omegaPow c) ↔ ∀ k ∈ ks, k = c := by
  constructor
  · intro h
    have hmul : mul (omegaPow (-c)) (sumOmega ks) = ofInt (ks.length : Int) := by
      rw [h, scaleInt_mul_omegaPow]
    rw [mul_omegaPow_sumOmega] at hmul
    have hlen : (ks.map (fun k => -c + k)).length = ks.length := List.length_map _
    rw [← hlen] at hmul
    have hall := (sumOmega_eq_ofInt_len_iff (ks.map (fun k => -c + k))).mp hmul
    intro k hk
    have h0 : -c + k = 0 := hall (-c + k) (List.mem_map_of_mem hk)
    have hfin : ∀ a b : Fin 8, -a + b = 0 → b = a := by decide
    exact hfin c k h0
  · intro h
    have hmap : ∀ u ∈ ks.map (fun k => -c + k), u = 0 := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
      rw [h k hk]
      have hfin : ∀ a : Fin 8, -a + a = 0 := by decide
      exact hfin c
    have h0 := (sumOmega_eq_ofInt_len_iff (ks.map (fun k => -c + k))).mpr hmap
    rw [List.length_map, ← mul_omegaPow_sumOmega] at h0
    have h1 := congrArg (mul (omegaPow c)) h0
    rw [mul_omegaPow_cancel_rev, mul_comm (omegaPow c) (ofInt _), ← scaleInt_eq_mul_ofInt] at h1
    exact h1

/-- Linear functional `a1 - a3`, maximized at `+1` uniquely on `omega^1` and `omega^7`. -/
def projSqrt2 (x : Z8) : Int := x.a1 - x.a3

theorem projSqrt2_add (x y : Z8) : projSqrt2 (add x y) = projSqrt2 x + projSqrt2 y := by
  cases x; cases y; simp only [projSqrt2, add]; omega

theorem projSqrt2_omegaPow_le_one (k : Fin 8) : projSqrt2 (omegaPow k) ≤ 1 := by
  revert k; decide

theorem projSqrt2_omegaPow_eq_one_iff (k : Fin 8) :
    projSqrt2 (omegaPow k) = 1 ↔ k = 1 ∨ k = 7 := by
  revert k; decide

theorem projSqrt2_sumOmega_le_len (ks : List (Fin 8)) :
    projSqrt2 (sumOmega ks) ≤ (ks.length : Int) := by
  induction ks with
  | nil => exact Int.le_refl 0
  | cons k ks ih =>
    rw [sumOmega, projSqrt2_add, List.length_cons]
    have hk := projSqrt2_omegaPow_le_one k
    omega

/-- Choice-free count of occurrences of `target` in a `List (Fin 8)`. -/
def countFin8 (target : Fin 8) : List (Fin 8) → Nat
  | [] => 0
  | x :: xs => cond (Nat.beq x.1 target.1) 1 0 + countFin8 target xs

theorem sumOmega_a1_eq_count1 (ks : List (Fin 8)) (h : ∀ k ∈ ks, k = 1 ∨ k = 7) :
    (sumOmega ks).a1 = ((countFin8 1 ks : Nat) : Int) := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.Mem.head xs)
    have hxs : ∀ k ∈ xs, k = 1 ∨ k = 7 := fun k hk => h k (List.Mem.tail x hk)
    rw [sumOmega, add, ih hxs]
    rcases hx with rfl | rfl
    · have h1 : (omegaPow 1).a1 = 1 := rfl
      have hc : countFin8 1 (1 :: xs) = 1 + countFin8 1 xs := rfl
      rw [h1, hc]; dsimp
    · have h7 : (omegaPow 7).a1 = 0 := rfl
      have hc : countFin8 1 (7 :: xs) = 0 + countFin8 1 xs := rfl
      rw [h7, hc]; dsimp

theorem odd_line_all_17 (ms : List (Fin 8))
    (hproj : projSqrt2 (sumOmega ms) = (ms.length : Int)) :
    ∀ m ∈ ms, m = 1 ∨ m = 7 := by
  induction ms with
  | nil => intro m hm; cases hm
  | cons x xs ih =>
    rw [sumOmega, projSqrt2_add, List.length_cons] at hproj
    have hx := projSqrt2_omegaPow_le_one x
    have hxs := projSqrt2_sumOmega_le_len xs
    have hx1 : projSqrt2 (omegaPow x) = 1 := by omega
    have hxs1 : projSqrt2 (sumOmega xs) = (xs.length : Int) := by omega
    have hx17 := (projSqrt2_omegaPow_eq_one_iff x).mp hx1
    intro m hm
    cases hm with
    | head => exact hx17
    | tail _ hmem => exact ih hxs1 m hmem

/-- **Odd-Hadamard Line All-`N` Rigidity** (powers `(3,1)` and the entire `(2m+1, m)` line):
    If `sum_{k in ks} omega^k = N * sqrt(2) * omega^c` with `|ks| = 2*N`, then EVERY `k in ks`
    lies in `{c + 1, c + 7}`, and `ks` contains exactly `N` copies of `c + 1` and `N` copies of `c + 7`. -/
theorem odd_line_unit_sum_rigidity (ks : List (Fin 8)) (N : Nat) (c : Fin 8)
    (hlen : ks.length = 2 * N)
    (hsum : sumOmega ks = mul (scaleInt (N : Int) sqrt2) (omegaPow c)) :
    (∀ k ∈ ks, k = c + 1 ∨ k = c + 7) ∧
    countFin8 (c + 1) ks = N ∧
    countFin8 (c + 7) ks = N := by
  have hshift : sumOmega (ks.map (fun k => -c + k)) = scaleInt (N : Int) sqrt2 := by
    rw [← mul_omegaPow_sumOmega, hsum, mul_scaleInt_sqrt2_omegaPow]
  have hmlen : (ks.map (fun k => -c + k)).length = 2 * N := by simp [hlen]
  have hproj : projSqrt2 (sumOmega (ks.map (fun k => -c + k))) = ((ks.map (fun k => -c + k)).length : Int) := by
    rw [hshift, hmlen]; simp only [projSqrt2, scaleInt, sqrt2]; omega
  have hall_ms : ∀ m ∈ ks.map (fun k => -c + k), m = 1 ∨ m = 7 :=
    odd_line_all_17 (ks.map (fun k => -c + k)) hproj
  have ha1 : (sumOmega (ks.map (fun k => -c + k))).a1 = (N : Int) := by
    rw [hshift]; simp [scaleInt, sqrt2]
  have hcnt1_ms : countFin8 1 (ks.map (fun k => -c + k)) = N := by
    have hc := sumOmega_a1_eq_count1 (ks.map (fun k => -c + k)) hall_ms
    omega
  have hcount_shift : ∀ (target : Fin 8) (l : List (Fin 8)),
      countFin8 target (l.map (fun k => -c + k)) = countFin8 (c + target) l := by
    intro target l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map, countFin8, ih]
      have hiff : ∀ a b t : Fin 8, Nat.beq (-a + b).1 t.1 = Nat.beq b.1 (a + t).1 := by decide
      rw [hiff c x target]
  have hall_ks : ∀ k ∈ ks, k = c + 1 ∨ k = c + 7 := by
    intro k hk
    have hm := hall_ms (-c + k) (List.mem_map_of_mem hk)
    have hfin : ∀ a b : Fin 8, (-a + b = 1 ∨ -a + b = 7) → b = a + 1 ∨ b = a + 7 := by decide
    exact hfin c k hm
  have hcnt1 : countFin8 (c + 1) ks = N := by
    rw [← hcount_shift 1 ks]; exact hcnt1_ms
  have hsum_counts : ∀ l : List (Fin 8), (∀ k ∈ l, k = c + 1 ∨ k = c + 7) →
      countFin8 (c + 1) l + countFin8 (c + 7) l = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx := hl x (List.Mem.head xs)
      have hxs : ∀ k ∈ xs, k = c + 1 ∨ k = c + 7 := fun k hk => hl k (List.Mem.tail x hk)
      have hself : ∀ a : Fin 8, Nat.beq a.1 a.1 = true := by decide
      have hne : ∀ a : Fin 8, Nat.beq (a + 1).1 (a + 7).1 = false := by decide
      have hne' : ∀ a : Fin 8, Nat.beq (a + 7).1 (a + 1).1 = false := by decide
      simp only [countFin8, List.length_cons]
      rcases hx with rfl | rfl
      · rw [hself (c + 1), hne c]; dsimp [cond]; have := ih hxs; omega
      · rw [hne' c, hself (c + 7)]; dsimp [cond]; have := ih hxs; omega
  have hcnt7 : countFin8 (c + 7) ks = N := by
    have hs := hsum_counts ks hall_ks
    omega
  exact ⟨hall_ks, hcnt1, hcnt7⟩

/-- Exact 2-term sum-to-zero criterion: `omega^a + omega^b = 0 <-> b = a + 4`. -/
theorem two_term_zero_iff (a b : Fin 8) :
    add (omegaPow a) (omegaPow b) = zero ↔ b = a + 4 := by
  revert a b; decide

/-- Exact 2-term sum-to-`sqrt2` criterion: `omega^a + omega^b = sqrt2 * omega^c`. -/
theorem two_term_sqrt2_iff (a b c : Fin 8) :
    add (omegaPow a) (omegaPow b) = mul sqrt2 (omegaPow c) ↔
      (a = c + 1 ∧ b = c + 7) ∨ (a = c + 7 ∧ b = c + 1) := by
  revert a b c; decide

/-- Exact 2-term sum-to-`2` criterion: `omega^a + omega^b = 2 * omega^c <-> a = c ∧ b = c`. -/
theorem two_term_two_iff (a b c : Fin 8) :
    add (omegaPow a) (omegaPow b) = scaleInt 2 (omegaPow c) ↔ a = c ∧ b = c := by
  revert a b c; decide

/-! ### Exact 1-Qubit Unscaled Transfer-Matrix Classification at `h = 2, 3, 4` -/

/-- Exact unscaled Hadamard `sqrt(2) * H` on a 1-qubit `Z8` statevector `(v0, v1)`. -/
def stepH (v : Z8 × Z8) : Z8 × Z8 :=
  (add v.1 v.2, sub v.1 v.2)

/-- Exact phase gate `diag(1, omega^th)` on a 1-qubit `Z8` statevector `(v0, v1)`. -/
def stepZ (th : Fin 8) (v : Z8 × Z8) : Z8 × Z8 :=
  (v.1, mulOmega th v.2)

/-- Unscaled `h = 2` chain: `(sqrt2 H) Z(t1) (sqrt2 H) |0>` (scale factor `2`). -/
def evalH2 (t1 : Fin 8) : Z8 × Z8 :=
  stepH (stepZ t1 (stepH (one, zero)))

/-- Unscaled `h = 3` chain: `(sqrt2 H) Z(t2) (sqrt2 H) Z(t1) (sqrt2 H) |0>` (scale factor `2*sqrt2`). -/
def evalH3 (t1 t2 : Fin 8) : Z8 × Z8 :=
  stepH (stepZ t2 (evalH2 t1))

/-- Unscaled `h = 4` chain: `(sqrt2 H) Z(t3) (sqrt2 H) Z(t2) (sqrt2 H) Z(t1) (sqrt2 H) |0>` (scale factor `4`). -/
def evalH4 (t1 t2 t3 : Fin 8) : Z8 × Z8 :=
  stepH (stepZ t3 (evalH3 t1 t2))

def targetBasis (scale : Z8) (b : Bool) (g : Fin 8) : Z8 × Z8 :=
  let amp := mul scale (omegaPow g)
  if b then (zero, amp) else (amp, zero)

/-- **Exact `(h = 2, rho_G = 1)` Classification (2 / 8 solutions):**
    `evalH2 t1 = 2 * omega^g |b>` iff `(t1 = 0, b = false, g = 0)` or `(t1 = 4, b = true, g = 0)`. -/
theorem classify_h2 (t1 : Fin 8) (b : Bool) (g : Fin 8) :
    evalH2 t1 = targetBasis (ofInt 2) b g ↔
      g = 0 ∧ t1 = (if b then 4 else 0) := by
  revert t1 b g; decide

/-- **Exact `(h = 3, rho_G = 1)` Classification (4 / 64 solutions):**
    `evalH3 t1 t2 = 2*sqrt2 * omega^g |b>` iff `t1 in {2, 6}`, `t2 = t1 + 4*b`, and `g = 1` (if `t1=2`) / `7` (if `t1=6`). -/
theorem classify_h3 (t1 t2 : Fin 8) (b : Bool) (g : Fin 8) :
    evalH3 t1 t2 = targetBasis (scaleInt 2 sqrt2) b g ↔
      ((t1 = 2 ∧ t2 = (if b then 6 else 2) ∧ g = 1) ∨
       (t1 = 6 ∧ t2 = (if b then 2 else 6) ∧ g = 7)) := by
  revert t1 t2 b g; decide

/-- O(1) decoder checking whether `x : Z8` equals `4 * omega^g`. -/
def decode4Omega (x : Z8) : Option (Fin 8) :=
  match x with
  | ⟨4, 0, 0, 0⟩ => some 0
  | ⟨0, 4, 0, 0⟩ => some 1
  | ⟨0, 0, 4, 0⟩ => some 2
  | ⟨0, 0, 0, 4⟩ => some 3
  | ⟨-4, 0, 0, 0⟩ => some 4
  | ⟨0, -4, 0, 0⟩ => some 5
  | ⟨0, 0, -4, 0⟩ => some 6
  | ⟨0, 0, 0, -4⟩ => some 7
  | _ => none

theorem mul_ofInt4_omegaPow_ne_zero (g : Fin 8) :
    (mul (ofInt 4) (omegaPow g) == zero) = false := by
  revert g; decide

theorem decode4Omega_eq_some_iff (x : Z8) (g : Fin 8) :
    decode4Omega x = some g ↔ x = mul (ofInt 4) (omegaPow g) := by
  constructor
  · intro h
    unfold decode4Omega at h
    split at h <;> cases h <;> rfl
  · intro h
    subst h
    revert g; decide

/-- O(1) decoder checking whether `v : Z8 × Z8` equals `targetBasis (ofInt 4) b g`. -/
def decodeBasis4 (v : Z8 × Z8) : Option (Bool × Fin 8) :=
  if v.2 == zero then
    match decode4Omega v.1 with
    | some g => some (false, g)
    | none => none
  else if v.1 == zero then
    match decode4Omega v.2 with
    | some g => some (true, g)
    | none => none
  else
    none

theorem decodeBasis4_eq_some_iff (v : Z8 × Z8) (b : Bool) (g : Fin 8) :
    decodeBasis4 v = some (b, g) ↔ v = targetBasis (ofInt 4) b g := by
  cases v with | mk v1 v2 =>
  constructor
  · intro h
    unfold decodeBasis4 at h
    by_cases h2 : v2 == zero
    · simp only [h2, ↓reduceIte] at h
      have hv2 : v2 = zero := eq_of_beq h2
      cases hd : decode4Omega v1 with
      | none => simp [hd] at h
      | some g0 =>
        simp [hd] at h
        rcases h with ⟨rfl, rfl⟩
        have hv1 := (decode4Omega_eq_some_iff v1 g0).mp hd
        simp [targetBasis, hv1, hv2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : v1 == zero
      · simp only [h1, ↓reduceIte] at h
        have hv1 : v1 = zero := eq_of_beq h1
        cases hd : decode4Omega v2 with
        | none => simp [hd] at h
        | some g0 =>
          simp [hd] at h
          rcases h with ⟨rfl, rfl⟩
          have hv2 := (decode4Omega_eq_some_iff v2 g0).mp hd
          simp [targetBasis, hv1, hv2]
      · simp [h1] at h
  · intro h
    rw [h]
    cases b
    · simp only [targetBasis, Bool.false_eq_true, ↓reduceIte, decodeBasis4, beq_self_eq_true]
      have hd := (decode4Omega_eq_some_iff (mul (ofInt 4) (omegaPow g)) g).mpr rfl
      rw [hd]
    · simp only [targetBasis, ↓reduceIte, decodeBasis4]
      rw [mul_ofInt4_omegaPow_ne_zero g]
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      have hd := (decode4Omega_eq_some_iff (mul (ofInt 4) (omegaPow g)) g).mpr rfl
      rw [hd]

/-- Closed-form `Option (Bool × Fin 8)` specification of all 56 / 512 solutions of `(h = 4, rho_G = 1)`. -/
def h4SpecOpt (t1 t2 t3 : Fin 8) : Option (Bool × Fin 8) :=
  if t1 = 0 then
    if t3 = 0 then some (false, 0)
    else if t3 = 4 then some (true, 0)
    else none
  else if t1 = 4 then
    if t3 = 4 then some (false, t2)
    else if t3 = 0 then some (true, t2)
    else none
  else
    if t2 = 0 then
      if t3 = -t1 then some (false, 0)
      else if t3 = -t1 + 4 then some (true, 0)
      else none
    else if t2 = 4 then
      if t3 = t1 then some (false, t1)
      else if t3 = t1 + 4 then some (true, t1)
      else none
    else
      none

/-- Exact 512-case kernel verification of `(h = 4, rho_G = 1)` transfer-matrix solutions. -/
theorem classify_h4_opt (t1 t2 t3 : Fin 8) :
    decodeBasis4 (evalH4 t1 t2 t3) = h4SpecOpt t1 t2 t3 := by
  revert t1 t2 t3; decide

/-- Exact algebraic predicate characterizing all 56 / 512 solutions of `(h = 4, rho_G = 1)`. -/
def isValidH4Spec (t1 t2 t3 : Fin 8) (b : Bool) (g : Fin 8) : Bool :=
  match h4SpecOpt t1 t2 t3 with
  | some (b', g') => (b' == b) && Nat.beq g'.1 g.1
  | none => false

private theorem opt_eq_some_iff (o : Option (Bool × Fin 8)) (b : Bool) (g : Fin 8) :
    o = some (b, g) ↔
      (match o with
       | some (b', g') => (b' == b) && Nat.beq g'.1 g.1
       | none => false) = true := by
  cases o with
  | none =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | some p =>
      rcases p with ⟨b', g'⟩
      constructor
      · intro h; cases h
        have hbeq : Nat.beq g.1 g.1 = true := by revert g; decide
        cases b <;> simp only [beq_self_eq_true, hbeq, Bool.true_and]
      · intro h
        have hbg : b' = b ∧ g' = g := by
          revert b' b g' g h; decide
        rcases hbg with ⟨rfl, rfl⟩
        rfl

/-- **Exact `(h = 4, rho_G = 1)` Classification Theorem (56 / 512 solutions):**
    For ALL `t1 t2 t3 g : Fin 8` and `b : Bool`, the unscaled 4-Hadamard transfer matrix
    hits `4 * omega^g |b>` IF AND ONLY IF `isValidH4Spec t1 t2 t3 b g = true`! -/
theorem classify_h4 (t1 t2 t3 : Fin 8) (b : Bool) (g : Fin 8) :
    evalH4 t1 t2 t3 = targetBasis (ofInt 4) b g ↔ isValidH4Spec t1 t2 t3 b g = true := by
  rw [← decodeBasis4_eq_some_iff, classify_h4_opt]
  exact opt_eq_some_iff (h4SpecOpt t1 t2 t3) b g

/-- Exact solution count of `(h = 4, rho_G = 1)` for a fixed parity triple `(p1, p2, p3)`
    (using 4-element even/odd lists so each triple checks only `4^3 = 64` cases). -/
def valsOfParity (p : Nat) : List (Fin 8) :=
  if p % 2 == 0 then [0, 2, 4, 6] else [1, 3, 5, 7]

def countH4ByParity (p1 p2 p3 : Nat) : Nat :=
  (valsOfParity p1).foldl (fun acc t1 =>
    (valsOfParity p2).foldl (fun acc2 t2 =>
      (valsOfParity p3).foldl (fun acc3 t3 =>
        match h4SpecOpt t1 t2 t3 with
        | some _ => acc3 + 1
        | none => acc3) acc2) acc) 0

theorem h4_parity_counts :
    countH4ByParity 0 0 0 = 24 ∧
    countH4ByParity 0 1 0 = 16 ∧
    countH4ByParity 1 0 1 = 16 ∧
    countH4ByParity 1 1 0 = 0 ∧
    countH4ByParity 0 1 1 = 0 ∧
    countH4ByParity 1 0 0 = 0 ∧
    countH4ByParity 0 0 1 = 0 ∧
    countH4ByParity 1 1 1 = 0 := by
  decide

/-- Exact `(h = 4, rho_G = 1)` Case-2 angle law (all 16 even solutions with `t2 in {0, 4}`):
    writing `t1 = 2*a1 + 4*g1` and `t2 = 4*g2`, `evalH4 t1 t2 t3 = 4 * omega^g |b>` iff
    `t3 = 2*a1 + 4*(g1 XOR (a1 && !g2) XOR b)` and `g = if g2 then t1 else 0`. -/
theorem h4_case2_angle_law (a1 g1 g2 b : Bool) (t3 g : Fin 8) :
    let t1 : Fin 8 := (if a1 then 2 else 0) + (if g1 then 4 else 0)
    let t2 : Fin 8 := if g2 then 4 else 0
    isValidH4Spec t1 t2 t3 b g = true ↔
      t3 = (if a1 then 2 else 0) + (if xor g1 (xor (a1 && !g2) b) then 4 else 0) ∧
      g = (if g2 then t1 else 0) := by
  revert a1 g1 g2 b t3 g; decide

end Z8
end SeamIsotropy
