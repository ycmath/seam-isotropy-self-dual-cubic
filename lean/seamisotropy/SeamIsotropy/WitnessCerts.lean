/-
  SeamIsotropy.WitnessCerts — Pure kernel-checked finite witness certificates
  (strictly kernel `decide`, choice-free):
    * All 3 non-degenerate n = 6 orbits (D_2, triangle, GF(4))
    * All 6 non-degenerate n = 7 orbits (factor_sp6, line f_7, D2_ext2, Fano, GF(4)-ext, G_2(2))
    * Both tight non-degenerate n = 8 orbits (h18 / f_8 and i18_1)
    * Rank-spectrum insufficiency witness at n = 8 (f_8 vs W_cross_ext sharing {2:9, 4:102, 6:144})
    * All 6 tight non-degenerate n = 9 orbits (d20+, D_3, c20_3, c20_4, f_9, and Pless j_20)
    * Golay low = 0 tight breakthroughs at n = 10 (g_22, |S| = 21, d_min = 6) and
      n = 11 (G_24, |S| = 23, d_min = 8).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly within [propext, Quot.sound].
-/
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian
import SeamIsotropy.SelfDualEmbedding
import SeamIsotropy.SliceRankGriesmer

namespace SeamIsotropy

/-! ### 1. Fast GMP-Friendly Bitmask Bridge to Core Parity-Set Types -/

/-- Extract bit k of a natural number mask using GMP-primitive div/mod. -/
def bitOf (x k : Nat) : Bool := Nat.beq ((x / 2 ^ k) % 2) 1

/-- Decode a Nat bitmask into Vec n. -/
def maskToVec (n : Nat) (x : Nat) : Vec n := fun i => bitOf x i.1

/-- Decode a list of Nat bitmasks into a parity list List (Vec n). -/
def maskListToVecList (n : Nat) : List Nat → List (Vec n)
  | []      => []
  | x :: xs => maskToVec n x :: maskListToVecList n xs

theorem maskListToVecList_length (n : Nat) : (L : List Nat) →
    (maskListToVecList n L).length = L.length
  | []      => rfl
  | _ :: xs => by dsimp [maskListToVecList, List.length]; rw [maskListToVecList_length n xs]

def moment1Mask : List Nat → Nat → Bool
  | [],      _ => false
  | x :: xs, a => xor (bitOf x a) (moment1Mask xs a)

def moment2Mask : List Nat → Nat → Nat → Bool
  | [],      _, _ => false
  | x :: xs, a, b => xor (bitOf x a && bitOf x b) (moment2Mask xs a b)

def moment3Mask : List Nat → Nat → Nat → Nat → Bool
  | [],      _, _, _ => false
  | x :: xs, a, b, c => xor (bitOf x a && bitOf x b && bitOf x c) (moment3Mask xs a b c)

theorem moment1_maskList (n : Nat) : (L : List Nat) → (a : Fin n) →
    moment1 (maskListToVecList n L) a = moment1Mask L a.1
  | [],      _ => rfl
  | x :: xs, a => by dsimp [maskListToVecList, moment1, moment1Mask, maskToVec]; rw [moment1_maskList n xs a]

theorem moment2_maskList (n : Nat) : (L : List Nat) → (a b : Fin n) →
    moment2 (maskListToVecList n L) a b = moment2Mask L a.1 b.1
  | [],      _, _ => rfl
  | x :: xs, a, b => by dsimp [maskListToVecList, moment2, moment2Mask, maskToVec]; rw [moment2_maskList n xs a b]

theorem moment3_maskList (n : Nat) : (L : List Nat) → (a b c : Fin n) →
    moment3 (maskListToVecList n L) a b c = moment3Mask L a.1 b.1 c.1
  | [],      _, _, _ => rfl
  | x :: xs, a, b, c => by dsimp [maskListToVecList, moment3, moment3Mask, maskToVec]; rw [moment3_maskList n xs a b c]

/-- Sort 3 natural numbers in ascending order. -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if y ≤ c then (x, y, c)
  else if x ≤ c then (x, c, y)
  else (c, x, y)

theorem sort3_sym12 (a b c : Nat) : sort3 a b c = sort3 b a c := by
  dsimp [sort3]
  by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
  · have e : a = b := by omega
    subst e; rfl
  · simp only [hab, hba, ite_true, ite_false]
  · simp only [hab, hba, ite_true, ite_false]
  · omega

theorem sort3_sym23 (a b c : Nat) : sort3 a b c = sort3 a c b := by
  dsimp [sort3]
  by_cases hab : a ≤ b <;> by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c <;> by_cases hcb : c ≤ b
  · have e : b = c := by omega
    subst e; rfl
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · omega
  · omega
  · omega
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · omega
  · omega
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · omega
  · omega
  · have e : b = c := by omega
    subst e; rfl
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · simp only [hab, hac, hbc, hcb, ite_true, ite_false]
  · omega

theorem nat_beq_comm (x y : Nat) : Nat.beq x y = Nat.beq y x := by
  cases h1 : Nat.beq x y <;> cases h2 : Nat.beq y x
  · rfl
  · have e := Nat.eq_of_beq_eq_true h2; rw [e, Nat.beq_refl] at h1; cases h1
  · have e := Nat.eq_of_beq_eq_true h1; rw [e, Nat.beq_refl] at h2; cases h2
  · rfl

def memTriple : List (Nat × Nat × Nat) → Nat × Nat × Nat → Bool
  | [],            _       => false
  | (x, y, z) :: t, (a, b, c) =>
      (Nat.beq x a && Nat.beq y b && Nat.beq z c) || memTriple t (a, b, c)

/-- Construct an Alt3Form n from a list of sorted index triples (i, j, k) with i < j < k. -/
def edgesToAlt3 (n : Nat) (edges : List (Nat × Nat × Nat)) : Alt3Form n where
  eval a b c :=
    if Nat.beq a.1 b.1 || Nat.beq b.1 c.1 || Nat.beq a.1 c.1 then false
    else memTriple edges (sort3 a.1 b.1 c.1)
  sym12 := by
    intro a b c
    have heq : (Nat.beq a.1 b.1 || Nat.beq b.1 c.1 || Nat.beq a.1 c.1) =
               (Nat.beq b.1 a.1 || Nat.beq a.1 c.1 || Nat.beq b.1 c.1) := by
      rw [nat_beq_comm a.1 b.1]
      cases Nat.beq b.1 a.1 <;> cases Nat.beq b.1 c.1 <;> cases Nat.beq a.1 c.1 <;> rfl
    rw [heq, sort3_sym12]
  sym23 := by
    intro a b c
    have heq : (Nat.beq a.1 b.1 || Nat.beq b.1 c.1 || Nat.beq a.1 c.1) =
               (Nat.beq a.1 c.1 || Nat.beq c.1 b.1 || Nat.beq a.1 b.1) := by
      rw [nat_beq_comm b.1 c.1]
      cases Nat.beq a.1 b.1 <;> cases Nat.beq c.1 b.1 <;> cases Nat.beq a.1 c.1 <;> rfl
    rw [heq, sort3_sym23]
  alt12 := by
    intro a c
    rw [Nat.beq_refl]; rfl

theorem moment2_sym12 {n : Nat} (S : List (Vec n)) (a b : Fin n) :
    moment2 S a b = moment2 S b a := by
  induction S with
  | nil => rfl
  | cons y ys ih => dsimp [moment2]; rw [ih, Bool.and_comm]

theorem moment3_sym12 {n : Nat} (S : List (Vec n)) (a b c : Fin n) :
    moment3 S a b c = moment3 S b a c := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment3]; rw [ih]
      cases y a <;> cases y b <;> cases y c <;> rfl

theorem moment3_sym23 {n : Nat} (S : List (Vec n)) (a b c : Fin n) :
    moment3 S a b c = moment3 S a c b := by
  induction S with
  | nil => rfl
  | cons y ys ih =>
      dsimp [moment3]; rw [ih]
      cases y a <;> cases y b <;> cases y c <;> rfl

/-- Universal Boolean quantifier over Fin n. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => true
  | n + 1, f => allFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) && f ⟨n, Nat.lt_succ_self n⟩

theorem allFin_true_iff : (n : Nat) → (f : Fin n → Bool) →
    allFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0,     _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
      dsimp [allFin]
      constructor
      · intro h i
        cases hl : allFin n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with
        | false => rw [hl, Bool.false_and] at h; cases h
        | true =>
            rw [hl, Bool.true_and] at h
            by_cases hlt : i.1 < n
            · exact (allFin_true_iff n _).mp hl ⟨i.1, hlt⟩
            · have hi_lt : i.1 < n + 1 := i.2
              have hv : i.1 = n := by omega
              have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hv
              rw [heq]; exact h
      · intro hall
        rw [(allFin_true_iff n _).mpr (fun j => hall ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
            hall ⟨n, Nat.lt_succ_self n⟩]; rfl

/-- Fast checker: checks M1 = 0, M2 = 0 (only a <= b), and M3 = edges (only a < b < c). -/
def checkRepMask (n : Nat) (L : List Nat) (edges : List (Nat × Nat × Nat)) : Bool :=
  allFin n (fun a => !(moment1Mask L a.1)) &&
  allFin n (fun a => allFin n (fun b =>
    if a.1 ≤ b.1 then !(moment2Mask L a.1 b.1) else true)) &&
  allFin n (fun a => allFin n (fun b => allFin n (fun c =>
    if a.1 < b.1 && b.1 < c.1 then
      Bool.beq (moment3Mask L a.1 b.1 c.1) (memTriple edges (a.1, b.1, c.1))
    else true)))

/-- Fast checker for pure-cubic parity list (M1 = 0, M2 = 0) without explicit edge list. -/
def checkPureCubicMask (n : Nat) (L : List Nat) : Bool :=
  allFin n (fun a => !(moment1Mask L a.1)) &&
  allFin n (fun a => allFin n (fun b =>
    if a.1 ≤ b.1 then !(moment2Mask L a.1 b.1) else true))

/-- Soundness theorem for checkPureCubicMask -> IsPureCubicList. -/
theorem isPureCubic_of_checkMask (n : Nat) (L : List Nat)
    (h : checkPureCubicMask n L = true) :
    IsPureCubicList (maskListToVecList n L) := by
  dsimp [checkPureCubicMask] at h
  cases h1 : allFin n (fun a => !(moment1Mask L a.1)) with
  | false => rw [h1, Bool.false_and] at h; cases h
  | true =>
      rw [h1, Bool.true_and] at h
      have hm1 := (allFin_true_iff n _).mp h1
      have hm2 := (allFin_true_iff n _).mp h
      constructor
      · intro a
        rw [moment1_maskList]
        have ha := hm1 a
        cases hm : moment1Mask L a.1 <;> rw [hm] at ha <;> first | rfl | cases ha
      · intro a b
        have hord : ∀ x y : Fin n, x.1 ≤ y.1 → moment2 (maskListToVecList n L) x y = false := by
          intro x y hxy
          rw [moment2_maskList]
          have hxy' := (allFin_true_iff n _).mp (hm2 x) y
          simp only [hxy, ite_true] at hxy'
          cases hm : moment2Mask L x.1 y.1 <;> rw [hm] at hxy' <;> first | rfl | cases hxy'
        by_cases hle : a.1 ≤ b.1
        · exact hord a b hle
        · rw [moment2_sym12]; exact hord b a (by omega)

/-- Soundness theorem for checkRepMask -> RepresentsPureCubic. -/
theorem representsPureCubic_of_checkMask (n : Nat) (L : List Nat) (edges : List (Nat × Nat × Nat))
    (h : checkRepMask n L edges = true) :
    RepresentsPureCubic (maskListToVecList n L) (edgesToAlt3 n edges) := by
  have hsplit : checkPureCubicMask n L = true ∧
      allFin n (fun a => allFin n (fun b => allFin n (fun c =>
        if a.1 < b.1 && b.1 < c.1 then
          Bool.beq (moment3Mask L a.1 b.1 c.1) (memTriple edges (a.1, b.1, c.1))
        else true))) = true := by
    dsimp [checkRepMask, checkPureCubicMask] at h ⊢
    cases h1 : allFin n (fun a => !(moment1Mask L a.1)) <;>
      cases h2 : allFin n (fun a => allFin n (fun b => if a.1 ≤ b.1 then !(moment2Mask L a.1 b.1) else true)) <;>
      simp only [h1, h2, Bool.false_and, Bool.true_and] at h ⊢
    · cases h
    · cases h
    · cases h
    · exact ⟨True.intro, h⟩
  have hpc := isPureCubic_of_checkMask n L hsplit.1
  have h3all := (allFin_true_iff n _).mp hsplit.2
  refine ⟨hpc, ?_⟩
  have hord : ∀ x y z : Fin n, x.1 < y.1 → y.1 < z.1 →
      moment3 (maskListToVecList n L) x y z = (edgesToAlt3 n edges).eval x y z := by
    intro x y z hxy hyz
    rw [moment3_maskList]
    have h1 := (allFin_true_iff n _).mp ((allFin_true_iff n _).mp (h3all x) y) z
    have hlt1 : decide (x.1 < y.1) = true := decide_eq_true hxy
    have hlt2 : decide (y.1 < z.1) = true := decide_eq_true hyz
    simp only [hlt1, hlt2, Bool.and_true, ite_true] at h1
    have hbeq : moment3Mask L x.1 y.1 z.1 = memTriple edges (x.1, y.1, z.1) := by
      cases hm : moment3Mask L x.1 y.1 z.1 <;> cases he : memTriple edges (x.1, y.1, z.1) <;>
        rw [hm, he] at h1 <;> first | rfl | cases h1
    rw [hbeq]
    dsimp [edgesToAlt3, sort3]
    have hne1 : Nat.beq x.1 y.1 = false := by
      cases hb : Nat.beq x.1 y.1
      · rfl
      · have e := Nat.eq_of_beq_eq_true hb; omega
    have hne2 : Nat.beq y.1 z.1 = false := by
      cases hb : Nat.beq y.1 z.1
      · rfl
      · have e := Nat.eq_of_beq_eq_true hb; omega
    have hne3 : Nat.beq x.1 z.1 = false := by
      cases hb : Nat.beq x.1 z.1
      · rfl
      · have e := Nat.eq_of_beq_eq_true hb; omega
    have hle1 : x.1 ≤ y.1 := by omega
    have hle2 : y.1 ≤ z.1 := by omega
    simp only [hne1, hne2, hne3, Bool.false_or, Bool.false_eq_true, ite_false, hle1, hle2, ite_true]
  intro a b c
  let S := maskListToVecList n L
  let T := edgesToAlt3 n edges
  by_cases hab : a = b
  · subst hab; rw [moment3_diag_12, hpc.2, T.alt12]
  · by_cases hbc : b = c
    · subst hbc; rw [moment3_sym12, moment3_sym23, moment3_diag_12, hpc.2, T.sym12, T.sym23, T.alt12]
    · by_cases hac : a = c
      · subst hac; rw [moment3_sym23, moment3_diag_12, hpc.2, T.sym23, T.alt12]
      · have hv1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        have hv2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
        have hv3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
        by_cases h1 : a.1 < b.1
        · by_cases h2 : b.1 < c.1
          · exact hord a b c h1 h2
          · by_cases h3 : a.1 < c.1
            · rw [moment3_sym23, T.sym23]; exact hord a c b h3 (by omega)
            · rw [moment3_sym23, moment3_sym12, T.sym23, T.sym12]; exact hord c a b (by omega) h1
        · by_cases h2 : a.1 < c.1
          · rw [moment3_sym12, T.sym12]; exact hord b a c (by omega) h2
          · by_cases h3 : b.1 < c.1
            · rw [moment3_sym12, moment3_sym23, T.sym12, T.sym23]; exact hord b c a h3 (by omega)
            · rw [moment3_sym12, moment3_sym23, moment3_sym12, T.sym12, T.sym23, T.sym12]
              exact hord c b a (by omega) (by omega)

/-- Fast reducedness checker on Nat bitmasks (all nonzero and pairwise distinct mod 2^n). -/
def checkReducedMask (n : Nat) (L : List Nat) : Bool :=
  let M := 2 ^ n
  allFin L.length (fun i => !(Nat.beq (L[i.1] % M) 0)) &&
  allFin L.length (fun i => allFin L.length (fun j =>
    if i.1 < j.1 then !(Nat.beq (L[i.1] % M) (L[j.1] % M)) else true))

theorem maskToVec_eq_iff_mod (n x y : Nat) :
    maskToVec n x = maskToVec n y → x % (2 ^ n) = y % (2 ^ n) := by
  induction n with
  | zero => intro _; have h1 : 2 ^ 0 = 1 := rfl; rw [h1, Nat.mod_one, Nat.mod_one]
  | succ k ih =>
      intro h
      have hlo : maskToVec k x = maskToVec k y := by
        funext i; exact congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hmodk := ih hlo
      have hbit := congrFun h ⟨k, Nat.lt_succ_self k⟩
      dsimp [maskToVec, bitOf] at hbit
      have hbit_eq : (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by
        cases hx : (x / 2 ^ k) % 2 with
        | zero =>
            cases hy : (y / 2 ^ k) % 2 with
            | zero => rfl
            | succ r =>
                have hr : r = 0 := by omega
                subst hr; rw [hx, hy] at hbit; cases hbit
        | succ rx =>
            have hrx : rx = 0 := by omega
            rw [hrx] at hx
            cases hy : (y / 2 ^ k) % 2 with
            | zero => rw [hx, hy] at hbit; cases hbit
            | succ ry =>
                have hry : ry = 0 := by omega
                rw [hrx, hry]
      have hdecomp : ∀ z : Nat, z % (2 ^ k * 2) = 2 ^ k * ((z / 2 ^ k) % 2) + z % 2 ^ k := by
        intro z
        have hlt1 : z % 2 ^ k < 2 ^ k := Nat.mod_lt z (Nat.two_pow_pos k)
        have hlt2 : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hlt : 2 ^ k * ((z / 2 ^ k) % 2) + z % 2 ^ k < 2 ^ k * 2 := by
          have : 2 ^ k * ((z / 2 ^ k) % 2) ≤ 2 ^ k := by
            cases hm : (z / 2 ^ k) % 2 with
            | zero => simp only [Nat.mul_zero]; exact Nat.zero_le _
            | succ r =>
                have hr : r = 0 := by omega
                rw [hr]; change 2 ^ k * 1 ≤ 2 ^ k; rw [Nat.mul_one]; exact Nat.le_refl _
          omega
        have hz : z = (2 ^ k * ((z / 2 ^ k) % 2) + z % 2 ^ k) + (2 ^ k * 2) * ((z / 2 ^ k) / 2) := by
          calc z = 2 ^ k * (z / 2 ^ k) + z % 2 ^ k := (Nat.div_add_mod z (2 ^ k)).symm
            _ = 2 ^ k * (2 * ((z / 2 ^ k) / 2) + (z / 2 ^ k) % 2) + z % 2 ^ k := by
                rw [Nat.div_add_mod (z / 2 ^ k) 2]
            _ = (2 ^ k * 2) * ((z / 2 ^ k) / 2) + 2 ^ k * ((z / 2 ^ k) % 2) + z % 2 ^ k := by
                rw [Nat.mul_add, Nat.mul_assoc]
            _ = (2 ^ k * ((z / 2 ^ k) % 2) + z % 2 ^ k) + (2 ^ k * 2) * ((z / 2 ^ k) / 2) := by omega
        conv => lhs; rw [hz]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      rw [hpow, hdecomp x, hdecomp y, hmodk, hbit_eq]

theorem maskListToVecList_get (n : Nat) : (L : List Nat) → (idx : Nat) → (hidx : idx < L.length) →
    (maskListToVecList n L)[idx]'(by rw [maskListToVecList_length]; exact hidx) = maskToVec n (L[idx]'hidx)
  | [],      _, hidx => by cases hidx
  | _ :: _,  0, _    => rfl
  | _ :: xs, k + 1, hidx => maskListToVecList_get n xs k (by dsimp [List.length] at hidx; omega)

theorem isReduced_of_checkMask (n : Nat) (L : List Nat) (h : checkReducedMask n L = true) :
    IsReducedParityList (maskListToVecList n L) := by
  dsimp [checkReducedMask] at h
  cases h1 : allFin L.length (fun i => !(Nat.beq (L[i.1] % 2 ^ n) 0)) with
  | false => rw [h1, Bool.false_and] at h; cases h
  | true =>
      rw [h1, Bool.true_and] at h
      have hnz := (allFin_true_iff L.length _).mp h1
      have hdis := (allFin_true_iff L.length _).mp h
      have hlen := maskListToVecList_length n L
      constructor
      · intro j hj0
        have hj' : j.1 < L.length := by omega
        rw [maskListToVecList_get n L j.1 hj'] at hj0
        have h0 : maskToVec n 0 = vzero n := by
          funext i; dsimp [maskToVec, bitOf, vzero]
          rw [Nat.zero_div]; rfl
        rw [← h0] at hj0
        have hmod := maskToVec_eq_iff_mod n (L[j.1]'hj') 0 hj0
        rw [Nat.zero_mod] at hmod
        have hbad := hnz ⟨j.1, hj'⟩
        rw [hmod, Nat.beq_refl] at hbad; cases hbad
      · intro j1 j2 hne heq
        have hj1 : j1.1 < L.length := by omega
        have hj2 : j2.1 < L.length := by omega
        rw [maskListToVecList_get n L j1.1 hj1, maskListToVecList_get n L j2.1 hj2] at heq
        have hmod := maskToVec_eq_iff_mod n (L[j1.1]'hj1) (L[j2.1]'hj2) heq
        have hvne : j1.1 ≠ j2.1 := fun e => hne (Fin.ext e)
        by_cases hlt : j1.1 < j2.1
        · have hbad := (allFin_true_iff L.length _).mp (hdis ⟨j1.1, hj1⟩) ⟨j2.1, hj2⟩
          simp only [hlt, ite_true] at hbad
          rw [hmod, Nat.beq_refl] at hbad; cases hbad
        · have hgt : j2.1 < j1.1 := by omega
          have hbad := (allFin_true_iff L.length _).mp (hdis ⟨j2.1, hj2⟩) ⟨j1.1, hj1⟩
          simp only [hgt, ite_true] at hbad
          rw [hmod, Nat.beq_refl] at hbad; cases hbad

/-! ### 2. Concrete n = 6, 7, 8, 9 Kernel-Checked Parity-Set Certificates -/

-- n = 6 (all 3 non-degenerate orbits)
def edges_n6_D2  : List (Nat × Nat × Nat) := [(0, 4, 5), (1, 2, 3)]
def mask_n6_D2   : List Nat := [1, 16, 17, 33, 34, 36, 38, 40, 42, 44, 46, 48, 49]

def edges_n6_tri : List (Nat × Nat × Nat) := [(0, 1, 5), (0, 2, 4), (1, 2, 3)]
def mask_n6_tri  : List Nat := [3, 5, 6, 8, 10, 12, 14, 16, 17, 20, 21, 32, 33, 34, 35]

def edges_n6_GF4 : List (Nat × Nat × Nat) := [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]
def mask_n6_GF4  : List Nat := [2, 4, 7, 10, 11, 33, 34, 40, 41, 44, 46, 50, 51, 53, 54, 61, 63]

theorem cert_n6_D2 :
    (maskListToVecList 6 mask_n6_D2).length = 13 ∧
    IsReducedParityList (maskListToVecList 6 mask_n6_D2) ∧
    RepresentsPureCubic (maskListToVecList 6 mask_n6_D2) (edgesToAlt3 6 edges_n6_D2) :=
  ⟨rfl, isReduced_of_checkMask 6 mask_n6_D2 (by decide),
   representsPureCubic_of_checkMask 6 mask_n6_D2 edges_n6_D2 (by decide)⟩

theorem cert_n6_tri :
    (maskListToVecList 6 mask_n6_tri).length = 15 ∧
    IsReducedParityList (maskListToVecList 6 mask_n6_tri) ∧
    RepresentsPureCubic (maskListToVecList 6 mask_n6_tri) (edgesToAlt3 6 edges_n6_tri) :=
  ⟨rfl, isReduced_of_checkMask 6 mask_n6_tri (by decide),
   representsPureCubic_of_checkMask 6 mask_n6_tri edges_n6_tri (by decide)⟩

theorem cert_n6_GF4 :
    (maskListToVecList 6 mask_n6_GF4).length = 17 ∧
    IsReducedParityList (maskListToVecList 6 mask_n6_GF4) ∧
    RepresentsPureCubic (maskListToVecList 6 mask_n6_GF4) (edgesToAlt3 6 edges_n6_GF4) :=
  ⟨rfl, isReduced_of_checkMask 6 mask_n6_GF4 (by decide),
   representsPureCubic_of_checkMask 6 mask_n6_GF4 edges_n6_GF4 (by decide)⟩

-- n = 7 (all 6 non-degenerate orbits)
def edges_n7_factor : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (0, 5, 6)]
def mask_n7_factor  : List Nat := [1, 32, 33, 64, 65, 104, 105, 112, 113, 122, 123, 124, 125, 126, 127]

def edges_n7_line   : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6)]
def mask_n7_line    : List Nat := [4, 12, 18, 22, 25, 27, 28, 29, 31, 40, 56, 64, 80, 96, 112]

def edges_n7_D2ext2 : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 6), (1, 4, 6), (3, 4, 5)]
def mask_n7_D2ext2  : List Nat := [10, 12, 13, 14, 15, 17, 27, 33, 41, 49, 57, 64, 65, 72, 75, 89, 91]

def edges_n7_Fano   : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
def mask_n7_Fano    : List Nat := [7, 10, 11, 13, 14, 16, 20, 32, 39, 57, 63, 64, 65, 108, 111, 113, 116, 120, 127]

def edges_n7_GF4ext : List (Nat × Nat × Nat) := [(0, 1, 6), (0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]
def mask_n7_GF4ext  : List Nat := [5, 10, 15, 17, 21, 24, 28, 35, 36, 40, 47, 50, 52, 58, 60, 64, 65, 66, 67]

def edges_n7_G2     : List (Nat × Nat × Nat) := [(0, 2, 3), (0, 2, 4), (0, 2, 6), (0, 5, 6), (1, 2, 5), (1, 3, 5), (1, 3, 6), (2, 3, 5), (2, 4, 6), (3, 4, 5)]
def mask_n7_G2      : List Nat := [10, 12, 14, 17, 24, 38, 42, 53, 56, 64, 70, 72, 78, 80, 81, 105, 109, 113, 116]

theorem cert_n7_factor_sp6 :
    (maskListToVecList 7 mask_n7_factor).length = 15 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_factor) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_factor) (edgesToAlt3 7 edges_n7_factor) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_factor (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_factor edges_n7_factor (by decide)⟩

theorem cert_n7_line :
    (maskListToVecList 7 mask_n7_line).length = 15 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_line) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_line) (edgesToAlt3 7 edges_n7_line) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_line (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_line edges_n7_line (by decide)⟩

theorem cert_n7_D2_ext2 :
    (maskListToVecList 7 mask_n7_D2ext2).length = 17 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_D2ext2) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_D2ext2) (edgesToAlt3 7 edges_n7_D2ext2) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_D2ext2 (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_D2ext2 edges_n7_D2ext2 (by decide)⟩

theorem cert_n7_Fano :
    (maskListToVecList 7 mask_n7_Fano).length = 19 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_Fano) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_Fano) (edgesToAlt3 7 edges_n7_Fano) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_Fano (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_Fano edges_n7_Fano (by decide)⟩

theorem cert_n7_GF4_ext :
    (maskListToVecList 7 mask_n7_GF4ext).length = 19 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_GF4ext) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_GF4ext) (edgesToAlt3 7 edges_n7_GF4ext) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_GF4ext (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_GF4ext edges_n7_GF4ext (by decide)⟩

theorem cert_n7_G2_octonion :
    (maskListToVecList 7 mask_n7_G2).length = 19 ∧
    IsReducedParityList (maskListToVecList 7 mask_n7_G2) ∧
    RepresentsPureCubic (maskListToVecList 7 mask_n7_G2) (edgesToAlt3 7 edges_n7_G2) :=
  ⟨rfl, isReduced_of_checkMask 7 mask_n7_G2 (by decide),
   representsPureCubic_of_checkMask 7 mask_n7_G2 edges_n7_G2 (by decide)⟩

-- n = 8 (both tight non-degenerate orbits + W_cross_ext rank-spectrum separation)
def edges_n8_h18   : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
def mask_n8_h18    : List Nat := [4, 9, 11, 13, 14, 15, 22, 30, 42, 50, 58, 66, 98, 146, 178, 210, 242]

def edges_n8_i18_1 : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (5, 6, 7)]
def mask_n8_i18_1  : List Nat := [1, 8, 9, 17, 26, 27, 28, 29, 30, 31, 48, 80, 112, 144, 176, 208, 240]

def edges_n8_W_cross_ext : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 5, 7)]

theorem cert_n8_h18 :
    (maskListToVecList 8 mask_n8_h18).length = 17 ∧
    IsReducedParityList (maskListToVecList 8 mask_n8_h18) ∧
    RepresentsPureCubic (maskListToVecList 8 mask_n8_h18) (edgesToAlt3 8 edges_n8_h18) :=
  ⟨rfl, isReduced_of_checkMask 8 mask_n8_h18 (by decide),
   representsPureCubic_of_checkMask 8 mask_n8_h18 edges_n8_h18 (by decide)⟩

theorem cert_n8_i18_1 :
    (maskListToVecList 8 mask_n8_i18_1).length = 17 ∧
    IsReducedParityList (maskListToVecList 8 mask_n8_i18_1) ∧
    RepresentsPureCubic (maskListToVecList 8 mask_n8_i18_1) (edgesToAlt3 8 edges_n8_i18_1) :=
  ⟨rfl, isReduced_of_checkMask 8 mask_n8_i18_1 (by decide),
   representsPureCubic_of_checkMask 8 mask_n8_i18_1 edges_n8_i18_1 (by decide)⟩

-- n = 9 (all 6 tight non-degenerate orbits, including Pless j_20 = c20_6)
def edges_n9_d20p  : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8)]
def mask_n9_d20p   : List Nat := [1, 128, 129, 256, 257, 416, 417, 448, 449, 488, 489, 496, 497, 506, 507, 508, 509, 510, 511]

def edges_n9_D3    : List (Nat × Nat × Nat) := [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
def mask_n9_D3     : List Nat := [1, 2, 3, 5, 6, 7, 68, 132, 196, 268, 276, 284, 292, 300, 308, 316, 324, 388, 452]

def edges_n9_c20_3 : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (6, 7, 8)]
def mask_n9_c20_3  : List Nat := [1, 32, 72, 73, 80, 81, 90, 91, 92, 93, 94, 95, 96, 161, 225, 289, 353, 417, 481]

def edges_n9_c20_4 : List (Nat × Nat × Nat) := [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)]
def mask_n9_c20_4  : List Nat := [32, 48, 64, 100, 105, 106, 107, 109, 110, 111, 116, 120, 124, 144, 208, 272, 336, 400, 464]

def edges_n9_line  : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7), (6, 7, 8)]
def mask_n9_line   : List Nat := [4, 9, 11, 13, 14, 15, 22, 30, 42, 58, 66, 98, 114, 146, 210, 306, 370, 434, 498]

def edges_n9_j20   : List (Nat × Nat × Nat) :=
  [(0, 1, 4), (0, 1, 6), (0, 1, 7), (0, 2, 3), (0, 2, 4), (0, 2, 6), (0, 2, 8),
   (0, 3, 4), (0, 3, 5), (0, 3, 7), (0, 5, 7), (0, 5, 8), (0, 6, 7), (0, 6, 8),
   (1, 2, 4), (1, 2, 5), (1, 2, 8), (1, 4, 5), (1, 4, 6), (1, 5, 8), (1, 6, 7),
   (2, 3, 4), (2, 3, 6), (2, 3, 8), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 4, 8),
   (2, 5, 8), (2, 6, 8), (2, 7, 8), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 4, 8),
   (3, 5, 6), (3, 5, 8), (3, 6, 7), (3, 7, 8), (4, 5, 7), (4, 5, 8), (4, 7, 8),
   (5, 6, 7), (5, 6, 8), (5, 7, 8)]
def mask_n9_j20    : List Nat := [1, 2, 4, 8, 16, 32, 38, 64, 101, 128, 188, 256, 306, 343, 345, 391, 400, 454, 493]

theorem cert_n9_d20_plus :
    (maskListToVecList 9 mask_n9_d20p).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_d20p) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_d20p) (edgesToAlt3 9 edges_n9_d20p) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_d20p (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_d20p edges_n9_d20p (by decide)⟩

theorem cert_n9_D3 :
    (maskListToVecList 9 mask_n9_D3).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_D3) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_D3) (edgesToAlt3 9 edges_n9_D3) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_D3 (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_D3 edges_n9_D3 (by decide)⟩

theorem cert_n9_c20_3 :
    (maskListToVecList 9 mask_n9_c20_3).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_c20_3) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_c20_3) (edgesToAlt3 9 edges_n9_c20_3) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_c20_3 (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_c20_3 edges_n9_c20_3 (by decide)⟩

theorem cert_n9_c20_4 :
    (maskListToVecList 9 mask_n9_c20_4).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_c20_4) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_c20_4) (edgesToAlt3 9 edges_n9_c20_4) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_c20_4 (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_c20_4 edges_n9_c20_4 (by decide)⟩

theorem cert_n9_line :
    (maskListToVecList 9 mask_n9_line).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_line) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_line) (edgesToAlt3 9 edges_n9_line) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_line (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_line edges_n9_line (by decide)⟩

theorem cert_n9_j20 :
    (maskListToVecList 9 mask_n9_j20).length = 19 ∧
    IsReducedParityList (maskListToVecList 9 mask_n9_j20) ∧
    RepresentsPureCubic (maskListToVecList 9 mask_n9_j20) (edgesToAlt3 9 edges_n9_j20) :=
  ⟨rfl, isReduced_of_checkMask 9 mask_n9_j20 (by decide),
   representsPureCubic_of_checkMask 9 mask_n9_j20 edges_n9_j20 (by decide)⟩

/-! ### 3. Rank-Spectrum Insufficiency Certificate at n = 8 (f_8 vs W_cross_ext) -/

/-- Compute the contraction rank of an n-qubit alternating cubic (from sorted edges)
    at a mask vector a using pure-BitVec/List Bool Gaussian elimination. -/
def xorRows (r1 r2 : List Bool) : List Bool :=
  List.zipWith xor r1 r2

def listRowRankAux : Nat → List (List Bool) → Nat
  | 0,     _    => 0
  | c + 1, rows =>
      match rows.find? (fun r => r.getD c false) with
      | none => listRowRankAux c rows
      | some piv =>
          let next := rows.map (fun r => if r.getD c false then xorRows r piv else r)
          1 + listRowRankAux c next

def addHist (a b : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (a0, a2, a4, a6, a8) := a
  let (b0, b2, b4, b6, b8) := b
  (a0 + b0, a2 + b2, a4 + b4, a6 + b6, a8 + b8)

def histOfRank (rk : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if rk == 0 then (1, 0, 0, 0, 0)
  else if rk == 2 then (0, 1, 0, 0, 0)
  else if rk == 4 then (0, 0, 1, 0, 0)
  else if rk == 6 then (0, 0, 0, 1, 0)
  else (0, 0, 0, 0, 1)

def rankHistBool8 (mkMat : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → List (List Bool)) :
    Nat × Nat × Nat × Nat × Nat :=
  let evalOne (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Nat × Nat × Nat × Nat × Nat :=
    if !(a0 || a1 || a2 || a3 || a4 || a5 || a6 || a7) then (0, 0, 0, 0, 0)
    else histOfRank (listRowRankAux 8 (mkMat a0 a1 a2 a3 a4 a5 a6 a7))
  let s (f : Bool → Nat × Nat × Nat × Nat × Nat) := addHist (f false) (f true)
  s fun a0 => s fun a1 => s fun a2 => s fun a3 =>
    s fun a4 => s fun a5 => s fun a6 => s fun a7 => evalOne a0 a1 a2 a3 a4 a5 a6 a7

/-- Exact contraction matrix of f_8 = x0x1x2 + x1x2x3 + x2x3x4 + x3x4x5 + x4x5x6 + x5x6x7. -/
def contractMat_f8 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : List (List Bool) :=
  [ [false, a2, a1, false, false, false, false, false],
    [a2, false, xor a0 a3, a2, false, false, false, false],
    [a1, xor a0 a3, false, xor a1 a4, a3, false, false, false],
    [false, a2, xor a1 a4, false, xor a2 a5, a4, false, false],
    [false, false, a3, xor a2 a5, false, xor a3 a6, a5, false],
    [false, false, false, a4, xor a3 a6, false, xor a4 a7, a6],
    [false, false, false, false, a5, xor a4 a7, false, a5],
    [false, false, false, false, false, a6, a5, false] ]

/-- Exact contraction matrix of W_cross_ext = x0x1x2 + x0x3x4 + x1x5x6 + x3x5x7. -/
def contractMat_W_cross_ext (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : List (List Bool) :=
  [ [false, a2, a1, a4, a3, false, false, false],
    [a2, false, a0, false, false, a6, a5, false],
    [a1, a0, false, false, false, false, false, false],
    [a4, false, false, false, a0, a7, false, a5],
    [a3, false, false, a0, false, false, false, false],
    [false, a6, false, a7, false, false, a1, a3],
    [false, a5, false, false, false, a1, false, false],
    [false, false, false, a5, false, a3, false, false] ]

/-- Kernel-verified n = 8 rank-spectrum separation witness:
    f_8 (h18, tight |S| = 17) and W_cross_ext share the EXACT same contraction-rank
    histogram {2: 9, 4: 102, 6: 144} across all 255 nonzero vectors in F_2^8. -/
theorem n8_f8_and_W_cross_ext_same_rank_hist :
    rankHistBool8 contractMat_f8 = (0, 9, 102, 144, 0) ∧
    rankHistBool8 contractMat_W_cross_ext = (0, 9, 102, 144, 0) := by
  decide

/-! ### 4. Golay Breakthrough Certificates: g_22 (n = 10, |S| = 21) and G_24 (n = 11, |S| = 23) -/

def mask_n10_g22 : List Nat :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 369, 226, 570, 395, 278, 45, 932, 840, 657, 220, 583]

def mask_n11_G24 : List Nat :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2047, 1477, 907, 1814, 1581, 1115, 183, 366, 732, 1464, 881, 1762]

def g22_gens : List Nat :=
  [888833, 2705410, 2158596, 3375112, 1400848, 1615904, 211008, 3414144, 1724672, 444928, 3023872]

def G24_gens : List Nat :=
  [16769025, 4681730, 9359364, 1945608, 3887120, 7770144, 15536192, 14299264, 11825408, 6877696, 13751296, 10729472]

/-- Constructive kernel certificate for the shortened Golay [22, 11, 6] tight cubic on n = 10:
    21 reduced nonzero parities with vanishing M_1 and M_2 (hence |S| = 2*10 + 1). -/
theorem cert_n10_golay_g22_parity_set :
    (maskListToVecList 10 mask_n10_g22).length = 21 ∧
    IsReducedParityList (maskListToVecList 10 mask_n10_g22) ∧
    IsPureCubicList (maskListToVecList 10 mask_n10_g22) :=
  ⟨rfl, isReduced_of_checkMask 10 mask_n10_g22 (by decide),
   isPureCubic_of_checkMask 10 mask_n10_g22 (by decide)⟩

/-- Constructive kernel certificate for the extended Golay [24, 12, 8] tight cubic on n = 11:
    23 reduced nonzero parities with vanishing M_1 and M_2 (hence |S| = 2*11 + 1). -/
theorem cert_n11_golay_G24_parity_set :
    (maskListToVecList 11 mask_n11_G24).length = 23 ∧
    IsReducedParityList (maskListToVecList 11 mask_n11_G24) ∧
    IsPureCubicList (maskListToVecList 11 mask_n11_G24) :=
  ⟨rfl, isReduced_of_checkMask 11 mask_n11_G24 (by decide),
   isPureCubic_of_checkMask 11 mask_n11_G24 (by decide)⟩

/-- Convert a list of k Nat bitmasks of width m into a Mat k m generator matrix. -/
def gensToMat (k m : Nat) (gens : List Nat) : Mat k m :=
  fun i j => bitOf (gens.getD i.1 0) j.1

/-- Fast pairwise self-orthogonality checker on a list of Nat bitmasks of width m. -/
def vdotMask (m x y : Nat) : Bool :=
  xorFin m (fun j => bitOf x j.1 && bitOf y j.1)

def checkSelfOrthGens (k m : Nat) (gens : List Nat) : Bool :=
  allFin k (fun i => allFin k (fun j => !(vdotMask m (gens.getD i.1 0) (gens.getD j.1 0))))

theorem isSelfOrth_of_checkGens (k m : Nat) (gens : List Nat)
    (h : checkSelfOrthGens k m gens = true) :
    IsSelfOrthogonal (gensToMat k m gens) := by
  intro i j
  have hi := (allFin_true_iff k _).mp h i
  have hj := (allFin_true_iff k _).mp hi j
  change vdotMask m (gens.getD i.1 0) (gens.getD j.1 0) = false
  cases hv : vdotMask m (gens.getD i.1 0) (gens.getD j.1 0) <;>
    rw [hv] at hj <;> first | rfl | cases hj

/-- Check that a list of m generators of width 2m is in systematic form [I_m | P]. -/
def checkSysIdent (m : Nat) (gens : List Nat) : Bool :=
  allFin m (fun i => allFin m (fun j =>
    Bool.beq (bitOf (gens.getD i.1 0) j.1) (beqFin i j)))

theorem isSysIdent_of_check (m : Nat) (gens : List Nat) (h : checkSysIdent m gens = true) :
    ∀ i j : Fin m, gensToMat m (2 * m) gens i ⟨j.1, by omega⟩ = beqFin i j := by
  intro i j
  have hi := (allFin_true_iff m _).mp h i
  have hj := (allFin_true_iff m _).mp hi j
  dsimp [gensToMat]
  cases h1 : bitOf (gens.getD i.1 0) j.1 <;> cases h2 : beqFin i j <;>
    rw [h1, h2] at hj <;> first | rfl | cases hj

/-- Any systematic [I_m | P] matrix has full row rank m. -/
theorem sysIdent_full_rank {m : Nat} (G : Mat m (2 * m))
    (hsys : ∀ i j : Fin m, G i ⟨j.1, by omega⟩ = beqFin i j) :
    matRank G = m := by
  have hker0 : ∀ c : Vec m, rowCombo G c = vzero (2 * m) → c = vzero m := by
    intro c hc
    funext j
    have hj := congrFun hc ⟨j.1, by omega⟩
    dsimp [rowCombo, matVecMul, matTrans, vzero] at hj ⊢
    have h1 : ∀ i : Fin m, (G i ⟨j.1, by omega⟩ && c i) = (beqFin j i && c i) := by
      intro i; rw [hsys i j, beqFin_comm]
    rw [xorFin_congr m h1, xorFin_delta_left] at hj
    exact hj
  have hnull0 : matNullity (matTrans G) = 0 := by
    cases hn : matNullity (matTrans G) with
    | zero => rfl
    | succ _ =>
        rcases exists_nonzero_ker (matTrans G) (by omega) with ⟨c, hc, hne⟩
        exact False.elim (hne (hker0 c hc))
  have hrn := (rank_nullity_rect (matTrans G)).1
  rw [← matRank_trans]; omega

/-- Weight-1 decomposition lemma. -/
theorem vweight_one_eq_unit {m : Nat} (c : Vec m) (hw : vweight c = 1) :
    ∃ p : Fin m, c = unitVec m p := by
  cases hf : findFin m c with
  | none =>
      have h0 := findFin_none m c hf
      dsimp [vweight] at hw
      rw [countFin_congr m h0, countFin_false] at hw; cases hw
  | some p =>
      have hp : c p = true := findFin_some m c p hf
      refine ⟨p, ?_⟩
      funext i
      dsimp [unitVec]
      cases hb : beqFin i p with
      | true => rw [(beqFin_true_iff i p).mp hb]; exact hp
      | false =>
          have hne : i ≠ p := (beqFin_false_iff i p).mp hb
          cases hci : c i with
          | false => rfl
          | true =>
              exfalso
              let g : Fin m → Bool := fun k => beqFin k i || beqFin k p
              have hsub : ∀ k : Fin m, g k = true → c k = true := by
                intro k hk; dsimp [g] at hk
                cases hki : beqFin k i with
                | true => rw [(beqFin_true_iff k i).mp hki]; exact hci
                | false =>
                    rw [hki, Bool.false_or] at hk
                    rw [(beqFin_true_iff k p).mp hk]; exact hp
              have hsum : ∀ (s : Nat) (u v : Fin s → Bool),
                  (∀ t, u t = true → v t = false) →
                  countFin s (fun t => u t || v t) = countFin s u + countFin s v := by
                intro s; induction s with
                | zero => intro _ _ _; rfl
                | succ s ih =>
                    intro u v hd; dsimp [countFin]
                    rw [ih (fun t => u ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
                           (fun t => v ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
                           (fun t ht => hd ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ht)]
                    cases hu : u ⟨s, Nat.lt_succ_self s⟩
                    · cases v ⟨s, Nat.lt_succ_self s⟩ <;> simp only [Bool.false_or, cond] <;> omega
                    · rw [hd ⟨s, Nat.lt_succ_self s⟩ hu]; simp only [Bool.true_or, cond]; omega
              have h2 : countFin m g = 2 := by
                rw [hsum m _ _ (fun k hk => by
                  rw [(beqFin_true_iff k i).mp hk]; exact (beqFin_false_iff i p).mpr hne),
                  countFin_delta m i, countFin_delta m p]
              have hle := countFin_le m g c hsub
              dsimp [vweight] at hw; omega

/-- Weight-3 decomposition lemma (reduces directly to vweight_two_indices). -/
theorem vweight_three_decomp {m : Nat} (c : Vec m) (hw : vweight c = 3) :
    ∃ p1 p2 p3 : Fin m, p1.1 < p2.1 ∧ p2.1 < p3.1 ∧
      c = vxor (vxor (unitVec m p1) (unitVec m p2)) (unitVec m p3) := by
  cases hf : findFin m c with
  | none =>
      have h0 := findFin_none m c hf
      dsimp [vweight] at hw
      rw [countFin_congr m h0, countFin_false] at hw; cases hw
  | some q =>
      have hq : c q = true := findFin_some m c q hf
      let c' : Vec m := vxor c (unitVec m q)
      have hwc' : vweight c' = 2 := by
        have hsum := vweight_vand_add_vxor c (unitVec m q)
        have hwu : vweight (unitVec m q) = 1 := countFin_delta m q
        have hwand : vweight (vand c (unitVec m q)) = 1 := by
          change countFin m (fun i => c i && beqFin i q) = 1
          have heq : ∀ i : Fin m, (c i && beqFin i q) = beqFin i q := by
            intro i
            cases hb : beqFin i q with
            | false => rw [Bool.and_false]
            | true => rw [(beqFin_true_iff i q).mp hb, hq]; rfl
          rw [countFin_congr m heq, countFin_delta m q]
        dsimp [c']; omega
      rcases vweight_two_indices c' hwc' with ⟨a, b, hab, ha, hb, hall⟩
      have hqa : q ≠ a := by
        intro e; subst e; dsimp [c', vxor, unitVec] at ha
        rw [hq, beqFin_self] at ha; cases ha
      have hqb : q ≠ b := by
        intro e; subst e; dsimp [c', vxor, unitVec] at hb
        rw [hq, beqFin_self] at hb; cases hb
      have hc_eq : c = vxor (vxor (unitVec m q) (unitVec m a)) (unitVec m b) := by
        have hc'_eq : c' = vxor (unitVec m a) (unitVec m b) := by
          funext i; dsimp [vxor, unitVec]
          cases hci : c' i with
          | true =>
              rcases hall i hci with h1 | h2
              · rw [h1, beqFin_self, (beqFin_false_iff a b).mpr hab]; rfl
              · rw [h2, beqFin_self, (beqFin_false_iff b a).mpr hab.symm]; rfl
          | false =>
              have h1 : i ≠ a := fun e => by rw [e, ha] at hci; cases hci
              have h2 : i ≠ b := fun e => by rw [e, hb] at hci; cases hci
              rw [(beqFin_false_iff i a).mpr h1, (beqFin_false_iff i b).mpr h2]; rfl
        have hrec : vxor c' (unitVec m q) = c := by
          dsimp [c']; rw [vxor_assoc, vxor_self, vxor_zero_right]
        rw [← hrec, hc'_eq]
        funext i; dsimp [vxor]
        cases unitVec m q i <;> cases unitVec m a i <;> cases unitVec m b i <;> rfl
      -- Sort the three distinct Fin m indices {q, a, b} into ascending order!
      have hperm : ∀ x y z : Fin m, x ≠ y → y ≠ z → x ≠ z →
          c = vxor (vxor (unitVec m x) (unitVec m y)) (unitVec m z) →
          ∃ p1 p2 p3 : Fin m, p1.1 < p2.1 ∧ p2.1 < p3.1 ∧
            c = vxor (vxor (unitVec m p1) (unitVec m p2)) (unitVec m p3) := by
        intro x y z hxy hyz hxz heq
        have hvx12 : ∀ u v w : Vec m, vxor (vxor u v) w = vxor (vxor v u) w := by
          intro u v w; rw [vxor_comm u v]
        have hvx23 : ∀ u v w : Vec m, vxor (vxor u v) w = vxor (vxor u w) v := by
          intro u v w; rw [vxor_assoc, vxor_comm v w, ← vxor_assoc]
        have h1 : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
        have h2 : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
        have h3 : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
        by_cases c1 : x.1 < y.1
        · by_cases c2 : y.1 < z.1
          · exact ⟨x, y, z, c1, c2, heq⟩
          · by_cases c3 : x.1 < z.1
            · exact ⟨x, z, y, c3, by omega, by rw [heq, hvx23]⟩
            · exact ⟨z, x, y, by omega, c1, by rw [heq, hvx23, hvx12]⟩
        · by_cases c2 : x.1 < z.1
          · exact ⟨y, x, z, by omega, c2, by rw [heq, hvx12]⟩
          · by_cases c3 : y.1 < z.1
            · exact ⟨y, z, x, c3, by omega, by rw [heq, hvx12, hvx23]⟩
            · exact ⟨z, y, x, by omega, by omega, by rw [heq, hvx12, hvx23, hvx12]⟩
      exact hperm q a b hqa hab hqb hc_eq

/-- Fast systematic weight checker for all linear combinations of weight 1, 2, 3 (only C(m,1)+C(m,2)+C(m,3) checks!). -/
def popWeightMask (len : Nat) (f : Fin len → Bool) : Nat := countFin len f

def checkSysWeights123 (d m : Nat) (gens : List Nat) : Bool :=
  let g (i : Fin m) (j : Fin (2 * m)) : Bool := bitOf (gens.getD i.1 0) j.1
  allFin m (fun i => decide (d ≤ countFin (2 * m) (g i))) &&
  allFin m (fun i => allFin m (fun j =>
    if i.1 < j.1 then decide (d ≤ countFin (2 * m) (fun col => xor (g i col) (g j col)))
    else true)) &&
  allFin m (fun i => allFin m (fun j => allFin m (fun k =>
    if i.1 < j.1 && j.1 < k.1 then
      decide (d ≤ countFin (2 * m) (fun col => xor (xor (g i col) (g j col)) (g k col)))
    else true)))

def checkRowsDiv4 (m : Nat) (gens : List Nat) : Bool :=
  allFin m (fun i => Nat.beq (countFin (2 * m) (fun col => bitOf (gens.getD i.1 0) col.1) % 4) 0)

/-- General systematic [I_m | P] self-dual minimum-distance theorem:
    if G = [I_m | P] is self-orthogonal and all weight-1, 2, 3 row combinations have
    weight >= 6, then EVERY nonzero codeword in C has weight >= 6! -/
theorem sys_self_dual_dmin_ge_6 {m : Nat} (G : Mat m (2 * m))
    (hsys : ∀ i j : Fin m, G i ⟨j.1, by omega⟩ = beqFin i j)
    (hso : IsSelfOrthogonal G)
    (h1 : ∀ i : Fin m, 6 ≤ vweight (G i))
    (h2 : ∀ i j : Fin m, i.1 < j.1 → 6 ≤ vweight (vxor (G i) (G j)))
    (h3 : ∀ i j k : Fin m, i.1 < j.1 → j.1 < k.1 → 6 ≤ vweight (vxor (vxor (G i) (G j)) (G k))) :
    ∀ c : Vec m, c ≠ vzero m → 6 ≤ vweight (rowCombo G c) := by
  intro c hc
  let v := rowCombo G c
  have hleft : ∀ j : Fin m, v ⟨j.1, by omega⟩ = c j := by
    intro j; dsimp [v, rowCombo, matVecMul, matTrans]
    rw [xorFin_congr m (fun i => by rw [hsys i j, beqFin_comm]), xorFin_delta_left]
  -- Split vweight v = vweight c + vweight_right v.
  have hsplit_cf : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
      countFin (a + b) f = countFin a (fun i => f ⟨i.1, by omega⟩) +
                           countFin b (fun i => f ⟨a + i.1, by omega⟩) := by
    intro a b; induction b with
    | zero => intro f; dsimp [countFin]
    | succ b ih =>
        intro f
        change countFin (a + b) (fun i => f ⟨i.1, by omega⟩) + cond (f ⟨a + b, by omega⟩) 1 0 =
               countFin a (fun i => f ⟨i.1, by omega⟩) +
               (countFin b (fun i => f ⟨a + i.1, by omega⟩) + cond (f ⟨a + b, by omega⟩) 1 0)
        rw [ih (fun i => f ⟨i.1, by omega⟩)]
        dsimp only; omega
  have h2m : 2 * m = m + m := by omega
  have hwt_split : vweight v = vweight c + countFin m (fun j => v ⟨m + j.1, by omega⟩) := by
    dsimp [vweight]
    have hcast : ∀ {a b : Nat} (h : a = b) (f : Fin a → Bool),
        countFin a f = countFin b (fun i => f ⟨i.1, by omega⟩) := by
      intro a b h f; subst h; rfl
    rw [hcast h2m v, hsplit_cf m m]
    congr 1
    apply countFin_congr m; intro j; exact hleft j
  -- Right half of v is nonzero (by I_m orthogonality).
  have hright_pos : 1 ≤ countFin m (fun j => v ⟨m + j.1, by omega⟩) := by
    cases hr : countFin m (fun j => v ⟨m + j.1, by omega⟩) with
    | succ _ => omega
    | zero =>
        exfalso; apply hc; funext i
        have hright0 : ∀ j : Fin m, v ⟨m + j.1, by omega⟩ = false := by
          intro j
          cases hvj : v ⟨m + j.1, by omega⟩ with
          | false => rfl
          | true =>
              have hle := countFin_le m (fun q => beqFin q j) (fun q => v ⟨m + q.1, by omega⟩)
                (fun q hq => by rw [(beqFin_true_iff q j).mp hq]; exact hvj)
              rw [countFin_delta] at hle; omega
        have horth : vdot (G i) v = false := by
          have h := self_orth_rowCombo hso (unitVec m i) c
          rw [rowCombo_unit] at h; exact h
        dsimp [vdot] at horth
        have hsplit_x : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
            xorFin (a + b) f = xor (xorFin a (fun q => f ⟨q.1, by omega⟩))
                                   (xorFin b (fun q => f ⟨a + q.1, by omega⟩)) := by
          intro a b; induction b with
          | zero => intro f; dsimp [xorFin]; rw [Bool.xor_false]
          | succ b ih =>
              intro f
              change xor (xorFin (a + b) (fun q => f ⟨q.1, by omega⟩)) (f ⟨a + b, by omega⟩) =
                     xor (xorFin a (fun q => f ⟨q.1, by omega⟩))
                         (xor (xorFin b (fun q => f ⟨a + q.1, by omega⟩)) (f ⟨a + b, by omega⟩))
              rw [ih (fun q => f ⟨q.1, by omega⟩), Bool.xor_assoc]
        rw [xorFin_cast h2m, hsplit_x m m] at horth
        have hz : ∀ j : Fin m, (G i ⟨m + j.1, by omega⟩ && v ⟨m + j.1, by omega⟩) = false := by
          intro j; rw [hright0 j, Bool.and_false]
        have hl : ∀ j : Fin m, (G i ⟨j.1, by omega⟩ && v ⟨j.1, by omega⟩) = (beqFin i j && c j) := by
          intro j; rw [hsys i j, hleft j]
        rw [xorFin_congr m hz, xorFin_false, Bool.xor_false, xorFin_congr m hl, xorFin_delta_left] at horth
        exact horth
  -- Every codeword has even weight.
  have heven : vweight v % 2 = 0 := by
    have h := self_orth_rowCombo hso c c
    rw [vdot_self, xorFin_eq_countFin_mod2] at h
    change Nat.beq (vweight v % 2) 1 = false at h
    cases hm : vweight v % 2 with
    | zero => rfl
    | succ r =>
        have hr : r = 0 := by omega
        rw [hr] at hm; rw [hm] at h; exact Bool.noConfusion h
  -- Case split on vweight c:
  cases hwc : vweight c with
  | zero =>
      exfalso; apply hc; funext j
      cases hcj : c j with
      | false => rfl
      | true =>
          have hle := countFin_le m (fun q => beqFin q j) c (fun q hq => by
            rw [(beqFin_true_iff q j).mp hq]; exact hcj)
          rw [countFin_delta] at hle; dsimp [vweight] at hwc; omega
  | succ k1 =>
      cases k1 with
      | zero =>
          rcases vweight_one_eq_unit c hwc with ⟨p, rfl⟩
          rw [rowCombo_unit]; exact h1 p
      | succ k2 =>
          cases k2 with
          | zero =>
              rcases vweight_two_indices c hwc with ⟨p1, p2, hne, hp1, hp2, hall⟩
              have hc2 : c = vxor (unitVec m p1) (unitVec m p2) := by
                funext i; dsimp [vxor, unitVec]
                cases hci : c i with
                | true =>
                    rcases hall i hci with h1' | h2'
                    · rw [h1', beqFin_self, (beqFin_false_iff p1 p2).mpr hne]; rfl
                    · rw [h2', beqFin_self, (beqFin_false_iff p2 p1).mpr hne.symm]; rfl
                | false =>
                    have h1' : i ≠ p1 := fun e => by rw [e, hp1] at hci; cases hci
                    have h2' : i ≠ p2 := fun e => by rw [e, hp2] at hci; cases hci
                    rw [(beqFin_false_iff i p1).mpr h1', (beqFin_false_iff i p2).mpr h2']; rfl
              rw [hc2, rowCombo_vxor, rowCombo_unit, rowCombo_unit]
              by_cases hlt : p1.1 < p2.1
              · exact h2 p1 p2 hlt
              · have hgt : p2.1 < p1.1 := by
                  have hv : p1.1 ≠ p2.1 := fun e => hne (Fin.ext e); omega
                rw [vxor_comm]; exact h2 p2 p1 hgt
          | succ k3 =>
              cases k3 with
              | zero =>
                  rcases vweight_three_decomp c hwc with ⟨p1, p2, p3, h12, h23, rfl⟩
                  rw [rowCombo_vxor, rowCombo_vxor, rowCombo_unit, rowCombo_unit, rowCombo_unit]
                  exact h3 p1 p2 p3 h12 h23
              | succ _ =>
                  change 6 ≤ vweight v
                  omega

/-- Doubly-even systematic [I_m | P] self-dual minimum-distance >= 8 theorem:
    if every row has weight == 0 (mod 4) and all weight-1, 2, 3 row combinations have
    weight >= 8, then EVERY nonzero codeword in C has weight >= 8! -/
theorem sys_doubly_even_dmin_ge_8 {m : Nat} (G : Mat m (2 * m))
    (hsys : ∀ i j : Fin m, G i ⟨j.1, by omega⟩ = beqFin i j)
    (hso : IsSelfOrthogonal G)
    (hdiv4 : ∀ i : Fin m, vweight (G i) % 4 = 0)
    (h1 : ∀ i : Fin m, 8 ≤ vweight (G i))
    (h2 : ∀ i j : Fin m, i.1 < j.1 → 8 ≤ vweight (vxor (G i) (G j)))
    (h3 : ∀ i j k : Fin m, i.1 < j.1 → j.1 < k.1 → 8 ≤ vweight (vxor (vxor (G i) (G j)) (G k))) :
    ∀ c : Vec m, c ≠ vzero m → 8 ≤ vweight (rowCombo G c) := by
  -- Every codeword has weight divisible by 4!
  have hcw_div4 : ∀ c : Vec m, vweight (rowCombo G c) % 4 = 0 := by
    -- By induction on the support size (vweight c):
    have hrec : ∀ (k : Nat) (c : Vec m), vweight c = k → vweight (rowCombo G c) % 4 = 0 := by
      intro k
      induction k with
      | zero =>
          intro c hwc
          have hc0 : c = vzero m := by
            funext j; cases hcj : c j with
            | false => rfl
            | true =>
                have hle := countFin_le m (fun q => beqFin q j) c (fun q hq => by
                  rw [(beqFin_true_iff q j).mp hq]; exact hcj)
                rw [countFin_delta] at hle; dsimp [vweight] at hwc; omega
          rw [hc0, rowCombo_zero]
          change countFin (2 * m) (fun _ => false) % 4 = 0
          rw [countFin_false]
      | succ k ih =>
          intro c hwc
          cases hf : findFin m c with
          | none =>
              have h0 := findFin_none m c hf
              dsimp [vweight] at hwc
              rw [countFin_congr m h0, countFin_false] at hwc; cases hwc
          | some p =>
              have hp : c p = true := findFin_some m c p hf
              let c' := vxor c (unitVec m p)
              have hwc' : vweight c' = k := by
                have hsum := vweight_vand_add_vxor c (unitVec m p)
                have hwu : vweight (unitVec m p) = 1 := countFin_delta m p
                have hwand : vweight (vand c (unitVec m p)) = 1 := by
                  change countFin m (fun i => c i && beqFin i p) = 1
                  have heq : ∀ i : Fin m, (c i && beqFin i p) = beqFin i p := by
                    intro i; cases hb : beqFin i p with
                    | false => rw [Bool.and_false]
                    | true => rw [(beqFin_true_iff i p).mp hb, hp]; rfl
                  rw [countFin_congr m heq, countFin_delta m p]
                dsimp [c']; omega
              have hprev := ih c' hwc'
              have hdecomp : c = vxor c' (unitVec m p) := by
                dsimp [c']; rw [vxor_assoc, vxor_self, vxor_zero_right]
              rw [hdecomp, rowCombo_vxor, rowCombo_unit,
                  vweight_vxor_mod4_of_orth _ _ (by
                    have h := self_orth_rowCombo hso c' (unitVec m p)
                    rw [rowCombo_unit] at h; exact h)]
              have hp4 := hdiv4 p
              omega
    intro c; exact hrec (vweight c) c rfl
  intro c hc
  have hge6 : 6 ≤ vweight (rowCombo G c) :=
    sys_self_dual_dmin_ge_6 G hsys hso
      (fun i => by have := h1 i; omega)
      (fun i j h => by have := h2 i j h; omega)
      (fun i j k h12 h23 => by have := h3 i j k h12 h23; omega) c hc
  have hmod4 := hcw_div4 c
  omega

/-- Soundness bridge from checkSysWeights123 to the 1/2/3-row weight hypotheses. -/
theorem sys_weights_of_check (d m : Nat) (gens : List Nat)
    (h : checkSysWeights123 d m gens = true) :
    (∀ i : Fin m, d ≤ vweight (gensToMat m (2 * m) gens i)) ∧
    (∀ i j : Fin m, i.1 < j.1 →
      d ≤ vweight (vxor (gensToMat m (2 * m) gens i) (gensToMat m (2 * m) gens j))) ∧
    (∀ i j k : Fin m, i.1 < j.1 → j.1 < k.1 →
      d ≤ vweight (vxor (vxor (gensToMat m (2 * m) gens i) (gensToMat m (2 * m) gens j))
                        (gensToMat m (2 * m) gens k))) := by
  dsimp [checkSysWeights123] at h
  cases h1 : allFin m (fun i => decide (d ≤ countFin (2 * m) (fun j => bitOf (gens.getD i.1 0) j.1))) with
  | false => rw [h1, Bool.false_and, Bool.false_and] at h; cases h
  | true =>
      rw [h1, Bool.true_and] at h
      cases h2 : allFin m (fun i => allFin m (fun j =>
          if i.1 < j.1 then decide (d ≤ countFin (2 * m) (fun col => xor (bitOf (gens.getD i.1 0) col.1) (bitOf (gens.getD j.1 0) col.1)))
          else true)) with
      | false => rw [h2, Bool.false_and] at h; cases h
      | true =>
          rw [h2, Bool.true_and] at h
          refine ⟨?_, ?_, ?_⟩
          · intro i
            exact of_decide_eq_true ((allFin_true_iff m _).mp h1 i)
          · intro i j hij
            have h' := (allFin_true_iff m _).mp ((allFin_true_iff m _).mp h2 i) j
            simp only [hij, ite_true] at h'
            exact of_decide_eq_true h'
          · intro i j k hij hjk
            have h' := (allFin_true_iff m _).mp ((allFin_true_iff m _).mp ((allFin_true_iff m _).mp h i) j) k
            have hlt1 : decide (i.1 < j.1) = true := decide_eq_true hij
            have hlt2 : decide (j.1 < k.1) = true := decide_eq_true hjk
            simp only [hlt1, hlt2, Bool.and_true, ite_true] at h'
            exact of_decide_eq_true h'

theorem rows_div4_of_check (m : Nat) (gens : List Nat) (h : checkRowsDiv4 m gens = true) :
    ∀ i : Fin m, vweight (gensToMat m (2 * m) gens i) % 4 = 0 := by
  intro i
  exact Nat.eq_of_beq_eq_true ((allFin_true_iff m _).mp h i)

/-- Full kernel-certified [22, 11, 6] shortened Golay SelfDualCode g_22. -/
def g22Code : SelfDualCode 11 where
  G := gensToMat 11 22 g22_gens
  self_orth := isSelfOrth_of_checkGens 11 22 g22_gens (by decide)
  full_rank := sysIdent_full_rank (gensToMat 11 22 g22_gens)
    (isSysIdent_of_check 11 g22_gens (by decide))

theorem cert_golay_g22_dmin_ge_6 :
    ∀ c : Vec 11, c ≠ vzero 11 → 6 ≤ vweight (rowCombo g22Code.G c) := by
  have hw := sys_weights_of_check 6 11 g22_gens (by decide)
  exact sys_self_dual_dmin_ge_6 g22Code.G
    (isSysIdent_of_check 11 g22_gens (by decide))
    g22Code.self_orth hw.1 hw.2.1 hw.2.2

/-- Full kernel-certified [24, 12, 8] extended Golay SelfDualCode G_24. -/
def G24Code : SelfDualCode 12 where
  G := gensToMat 12 24 G24_gens
  self_orth := isSelfOrth_of_checkGens 12 24 G24_gens (by decide)
  full_rank := sysIdent_full_rank (gensToMat 12 24 G24_gens)
    (isSysIdent_of_check 12 G24_gens (by decide))

theorem cert_golay_G24_dmin_ge_8 :
    ∀ c : Vec 12, c ≠ vzero 12 → 8 ≤ vweight (rowCombo G24Code.G c) := by
  have hw := sys_weights_of_check 8 12 G24_gens (by decide)
  exact sys_doubly_even_dmin_ge_8 G24Code.G
    (isSysIdent_of_check 12 G24_gens (by decide))
    G24Code.self_orth
    (rows_div4_of_check 12 G24_gens (by decide))
    hw.1 hw.2.1 hw.2.2

/-! ### 8. Golay Generator-to-Parity-Set Correspondence Certificates (A2-6) -/

/-- Fast checker certifying that puncturing rows 1..n of an (n+1) x (2n+2) generator matrix
    at coordinate 0 reproduces the parity-set mask list `masks` of length 2n+1 bit-for-bit. -/
def checkPunctureMatch (n : Nat) (gens masks : List Nat) : Bool :=
  Nat.beq masks.length (2 * n + 1) &&
  allFin n (fun i => !(bitOf (gens.getD (i.1 + 1) 0) 0)) &&
  allFin (2 * n + 1) (fun j => allFin n (fun i =>
    Bool.beq (bitOf (masks.getD j.1 0) i.1) (bitOf (gens.getD (i.1 + 1) 0) (j.1 + 1))))

theorem xorFin_eq_moment3Mask (a b c : Nat) : (L : List Nat) →
    xorFin L.length (fun j => bitOf (L.getD j.1 0) a && bitOf (L.getD j.1 0) b && bitOf (L.getD j.1 0) c) =
    moment3Mask L a b c
  | [] => rfl
  | x :: xs => by
      have hshift : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
          xorFin (m + 1) f = xor (f ⟨0, Nat.zero_lt_succ m⟩)
                                 (xorFin m (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
        intro m
        induction m with
        | zero => intro f; dsimp [xorFin]; rw [Bool.false_xor, Bool.xor_false]
        | succ m ih =>
            intro f
            change xor (xorFin (m + 1) (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                       (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
                   xor (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
                       (xor (xorFin m (fun j => f ⟨j.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.2)⟩))
                            (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
            rw [ih (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩), Bool.xor_assoc]
      dsimp [List.length, moment3Mask]
      rw [hshift xs.length]
      have htail : (fun j : Fin xs.length =>
          bitOf ((x :: xs).getD (j.1 + 1) 0) a &&
          bitOf ((x :: xs).getD (j.1 + 1) 0) b &&
          bitOf ((x :: xs).getD (j.1 + 1) 0) c) =
          (fun j : Fin xs.length =>
          bitOf (xs.getD j.1 0) a &&
          bitOf (xs.getD j.1 0) b &&
          bitOf (xs.getD j.1 0) c) := rfl
      rw [htail, xorFin_eq_moment3Mask a b c xs]
      rfl

theorem punctureMatch_of_check (n : Nat) (gens masks : List Nat)
    (h : checkPunctureMatch n gens masks = true) :
    let G := gensToMat (n + 1) (2 * (n + 1)) gens
    let W : Fin n → Vec (n + 1) := fun i => unitVec (n + 1) ⟨i.1 + 1, by omega⟩
    (∀ i : Fin n, rowCombo G (W i) ⟨0, by omega⟩ = false) ∧
    (∀ (j : Fin (2 * n + 1)) (i : Fin n),
      maskToVec n (masks.getD j.1 0) i = rowCombo G (W i) ⟨j.1 + 1, by omega⟩) ∧
    (∀ a b c : Fin n,
      codeForm G (W a) (W b) (W c) = moment3 (maskListToVecList n masks) a b c) := by
  dsimp [checkPunctureMatch] at h
  cases hlen : Nat.beq masks.length (2 * n + 1) with
  | false => rw [hlen, Bool.false_and, Bool.false_and] at h; cases h
  | true =>
      rw [hlen, Bool.true_and] at h
      cases h0 : allFin n (fun i => !(bitOf (gens.getD (i.1 + 1) 0) 0)) with
      | false => rw [h0, Bool.false_and] at h; cases h
      | true =>
          rw [h0, Bool.true_and] at h
          have hmlen : masks.length = 2 * n + 1 := Nat.eq_of_beq_eq_true hlen
          have hp0 : ∀ i : Fin n,
              rowCombo (gensToMat (n + 1) (2 * (n + 1)) gens)
                (unitVec (n + 1) ⟨i.1 + 1, by omega⟩) ⟨0, by omega⟩ = false := by
            intro i
            rw [rowCombo_unit]
            dsimp [gensToMat]
            have hi := (allFin_true_iff n _).mp h0 i
            cases hb : bitOf (gens.getD (i.1 + 1) 0) 0 <;> rw [hb] at hi <;> first | rfl | cases hi
          have hmatch : ∀ (j : Fin (2 * n + 1)) (i : Fin n),
              maskToVec n (masks.getD j.1 0) i =
              rowCombo (gensToMat (n + 1) (2 * (n + 1)) gens)
                (unitVec (n + 1) ⟨i.1 + 1, by omega⟩) ⟨j.1 + 1, by omega⟩ := by
            intro j i
            rw [rowCombo_unit]
            dsimp [maskToVec, gensToMat]
            have hj := (allFin_true_iff n _).mp ((allFin_true_iff (2 * n + 1) _).mp h j) i
            cases h1 : bitOf (masks.getD j.1 0) i.1 <;> cases h2 : bitOf (gens.getD (i.1 + 1) 0) (j.1 + 1) <;>
              rw [h1, h2] at hj <;> first | rfl | cases hj
          refine ⟨hp0, hmatch, ?_⟩
          intro a b c
          rw [moment3_maskList, ← xorFin_eq_moment3Mask a.1 b.1 c.1 masks]
          dsimp [codeForm, vtriple]
          have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [xorFin_cast h2n]
          have hshift : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
              xorFin (m + 1) f = xor (f ⟨0, Nat.zero_lt_succ m⟩)
                                     (xorFin m (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
            intro m
            induction m with
            | zero => intro f; dsimp [xorFin]; rw [Bool.false_xor, Bool.xor_false]
            | succ m ih =>
                intro f
                change xor (xorFin (m + 1) (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                           (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
                       xor (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
                           (xor (xorFin m (fun j => f ⟨j.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.2)⟩))
                                (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
                rw [ih (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩), Bool.xor_assoc]
          rw [hshift (2 * n + 1)]
          have hz0 : rowCombo (gensToMat (n + 1) (2 * (n + 1)) gens)
              (unitVec (n + 1) ⟨a.1 + 1, by omega⟩) ⟨0, by omega⟩ = false := hp0 a
          rw [hz0, Bool.false_and, Bool.false_and, Bool.false_xor]
          rw [xorFin_cast hmlen.symm]
          apply xorFin_congr masks.length
          intro j
          have hj : j.1 < 2 * n + 1 := by omega
          rw [← hmatch ⟨j.1, hj⟩ a, ← hmatch ⟨j.1, hj⟩ b, ← hmatch ⟨j.1, hj⟩ c]
          rfl

/-- Exact generator-to-parity-set correspondence for Golay g_22 (n = 10, |S| = 21):
    puncturing rows 1..10 of g22Code at coordinate 0 reproduces mask_n10_g22 bit-for-bit
    and matches its exact cubic moment form. -/
theorem cert_golay_g22_puncture_match :
    let W : Fin 10 → Vec 11 := fun i => unitVec 11 ⟨i.1 + 1, by omega⟩
    (∀ i : Fin 10, rowCombo g22Code.G (W i) ⟨0, by omega⟩ = false) ∧
    (∀ (j : Fin 21) (i : Fin 10),
      maskToVec 10 (mask_n10_g22.getD j.1 0) i = rowCombo g22Code.G (W i) ⟨j.1 + 1, by omega⟩) ∧
    (∀ a b c : Fin 10,
      codeForm g22Code.G (W a) (W b) (W c) = moment3 (maskListToVecList 10 mask_n10_g22) a b c) :=
  punctureMatch_of_check 10 g22_gens mask_n10_g22 (by decide)

/-- Exact generator-to-parity-set correspondence for extended Golay G_24 (n = 11, |S| = 23):
    puncturing rows 1..11 of G24Code at coordinate 0 reproduces mask_n11_G24 bit-for-bit
    and matches its exact cubic moment form. -/
theorem cert_golay_G24_puncture_match :
    let W : Fin 11 → Vec 12 := fun i => unitVec 12 ⟨i.1 + 1, by omega⟩
    (∀ i : Fin 11, rowCombo G24Code.G (W i) ⟨0, by omega⟩ = false) ∧
    (∀ (j : Fin 23) (i : Fin 11),
      maskToVec 11 (mask_n11_G24.getD j.1 0) i = rowCombo G24Code.G (W i) ⟨j.1 + 1, by omega⟩) ∧
    (∀ a b c : Fin 11,
      codeForm G24Code.G (W a) (W b) (W c) = moment3 (maskListToVecList 11 mask_n11_G24) a b c) :=
  punctureMatch_of_check 11 G24_gens mask_n11_G24 (by decide)

end SeamIsotropy
