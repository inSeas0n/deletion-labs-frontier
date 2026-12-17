import DeletionLabs

/-!
# Deletion-LABS Umbrella Module (`DeletionLabsUmbrella.lean`)

Single-import umbrella re-exporting `DeletionLabs` (kept 100% unmutated) and providing
strictly constructive (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`)
proofs of the 6 headline theorems whose original `DeletionLabs.lean` proofs invoked
`grind` or classical `simp`:
- `DeletionLabs.Constructive.delEnergyT_reverse`
- `DeletionLabs.Constructive.legendre_t1_chamberA_le_7_12`
- `DeletionLabs.Constructive.legendre_t1_chamberB_le_7_12`
- `DeletionLabs.Constructive.legendre_t1_witness_ge_7_12`
- `DeletionLabs.Constructive.legendre_t2_ridge_le_f2_star`
- `DeletionLabs.Constructive.legendre_t2_witness_pos`
-/

namespace DeletionLabs.Constructive

-- ============================================================================
-- Constructive proof of `delEnergyT_reverse` (0 Classical.choice)
-- ============================================================================

private theorem foldl_max_list_ge {α : Type} (f : α → Int) (l : List α) (init : Int) :
    ∀ x ∈ l, f x ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldl_cons]
    cases hx with
    | head =>
      have h1 : f a ≤ max init (f a) := Int.le_max_right init (f a)
      generalize max init (f a) = m at h1 ⊢
      clear ih
      induction t generalizing m with
      | nil => exact h1
      | cons b tb iht =>
        simp only [List.foldl_cons]
        exact iht (max m (f b)) (Int.le_trans h1 (Int.le_max_left m (f b)))
    | tail _ hxt =>
      exact ih (max init (f a)) x hxt

private theorem foldl_max_list_le {α : Type} (f : α → Int) (l : List α) (init B : Int)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc a => max acc (f a)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih (max init (f a))
    · exact Int.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩
    · intro x hx
      exact hall x (List.mem_cons_of_mem a hx)

private theorem delEnergyT_nonneg (t : Nat) (s : List Int) : 0 ≤ delEnergyT t s := by
  unfold delEnergyT
  suffices ∀ (l : List (List Int)) (m : Int), 0 ≤ m →
      0 ≤ l.foldl (fun acc b => max acc (energy b)) m by
    exact this _ 0 (Int.le_refl 0)
  intro l
  induction l with
  | nil => intro m hm; exact hm
  | cons b tb ih =>
    intro m hm
    simp only [List.foldl_cons]
    exact ih (max m (energy b)) (Int.le_trans hm (Int.le_max_left _ _))

private theorem deleteSubseqs_zero (s : List Int) : deleteSubseqs 0 s = [s] := by
  cases s <;> rfl

private theorem mem_deleteSubseqs_snoc_mp (t : Nat) (xs : List Int) (x : Int) (b : List Int)
    (h : b ∈ deleteSubseqs t (xs ++ [x])) :
    (0 < t ∧ b ∈ deleteSubseqs (t - 1) xs) ∨
    (∃ b', b' ∈ deleteSubseqs t xs ∧ b = b' ++ [x]) := by
  induction xs generalizing t b with
  | nil =>
    cases t with
    | zero =>
      cases h with
      | head => exact Or.inr ⟨[], List.mem_cons_self, rfl⟩
      | tail _ hnil => cases hnil
    | succ t' =>
      cases t' with
      | zero =>
        cases h with
        | head => exact Or.inl ⟨Nat.zero_lt_one, List.mem_cons_self⟩
        | tail _ hnil => cases hnil
      | succ t'' =>
        cases h
  | cons y ys ih =>
    cases t with
    | zero =>
      cases h with
      | head => exact Or.inr ⟨y :: ys, List.mem_cons_self, rfl⟩
      | tail _ hnil => cases hnil
    | succ t' =>
      change b ∈ deleteSubseqs t' (ys ++ [x]) ++ (deleteSubseqs (t' + 1) (ys ++ [x])).map (y :: ·) at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases ih t' b h1 with ⟨ht', hb⟩ | ⟨b', hb', rfl⟩
        · cases t' with
          | zero => cases ht'
          | succ t'' =>
            exact Or.inl ⟨Nat.succ_pos _, List.mem_append_left _ hb⟩
        · exact Or.inr ⟨b', List.mem_append_left _ hb', rfl⟩
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        rcases ih (t' + 1) u hu with ⟨_, hu'⟩ | ⟨b', hb', rfl⟩
        · cases t' with
          | zero =>
            rw [Nat.add_sub_cancel, deleteSubseqs_zero] at hu'
            cases hu' with
            | head => exact Or.inl ⟨Nat.zero_lt_one, List.mem_cons_self⟩
            | tail _ hnil => cases hnil
          | succ t'' =>
            exact Or.inl ⟨Nat.succ_pos _, List.mem_append_right _ (List.mem_map_of_mem hu')⟩
        · exact Or.inr ⟨y :: b', List.mem_append_right _ (List.mem_map_of_mem hb'), rfl⟩

private theorem mem_deleteSubseqs_reverse_mp (t : Nat) (s b : List Int)
    (h : b ∈ deleteSubseqs t s.reverse) : b.reverse ∈ deleteSubseqs t s := by
  induction s generalizing t b with
  | nil =>
    cases t with
    | zero =>
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hnil => cases hnil
    | succ t' => cases h
  | cons x xs ih =>
    rw [List.reverse_cons] at h
    rcases mem_deleteSubseqs_snoc_mp t xs.reverse x b h with ⟨ht, hb⟩ | ⟨b', hb', rfl⟩
    · cases t with
      | zero => cases ht
      | succ t' =>
        exact List.mem_append_left _ (ih t' b hb)
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      cases t with
      | zero =>
        rw [deleteSubseqs_zero] at hb'
        cases hb' with
        | head =>
          rw [List.reverse_reverse]
          exact List.mem_cons_self
        | tail _ hnil => cases hnil
      | succ t' =>
        exact List.mem_append_right _ (List.mem_map_of_mem (ih (t' + 1) b' hb'))

private theorem delEnergyT_reverse_le (t : Nat) (s : List Int) :
    delEnergyT t s.reverse ≤ delEnergyT t s := by
  unfold delEnergyT
  apply foldl_max_list_le
  · exact delEnergyT_nonneg t s
  · intro b hb
    have hbr : b.reverse ∈ deleteSubseqs t s := mem_deleteSubseqs_reverse_mp t s b hb
    rw [← energy_reverse b]
    exact foldl_max_list_ge energy (deleteSubseqs t s) 0 b.reverse hbr

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.delEnergyT_reverse`. -/
theorem delEnergyT_reverse (t : Nat) (s : List Int) :
    delEnergyT t s.reverse = delEnergyT t s := by
  apply Int.le_antisymm
  · exact delEnergyT_reverse_le t s
  · have h := delEnergyT_reverse_le t s.reverse
    rw [List.reverse_reverse] at h
    exact h

-- ============================================================================
-- Constructive Int ring & polynomial helpers (0 Classical.choice, 0 grind)
-- ============================================================================

private theorem pow2_eq (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem pow3_eq (a : Int) : a ^ 3 = a * a * a := by
  rw [Int.pow_succ, pow2_eq]

private theorem mul_pow2 (a b : Int) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  rw [pow2_eq, pow2_eq, pow2_eq]
  rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc]

private theorem neg_pow2 (a : Int) : (-a) ^ 2 = a ^ 2 := by
  rw [pow2_eq, pow2_eq, Int.neg_mul_neg]

private theorem sq_nonneg_int (a : Int) : 0 ≤ a ^ 2 := by
  rw [pow2_eq]
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hp := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hp
    exact hp

private theorem sq_pos_int {a : Int} (h : a ≠ 0) : 0 < a ^ 2 := by
  rw [pow2_eq]
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    have hpos := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at hpos
    exact hpos

private theorem sq_sub_sq (a b : Int) : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
  rw [pow2_eq, pow2_eq, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a b]
  omega

private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hd := sq_sub_sq a b
  have hp := Int.mul_nonneg (by omega : 0 ≤ b - a) (by omega : 0 ≤ b + a)
  omega

private theorem sq_lt_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hd := sq_sub_sq a b
  have hp := Int.mul_pos (by omega : 0 < b - a) (by omega : 0 < b + a)
  omega

private theorem linear_sq (c1 c2 x y : Int) :
    (c1 * x + c2 * y) ^ 2 = (c1 * c1) * (x * x) + (2 * c1 * c2) * (x * y) + (c2 * c2) * (y * y) := by
  rw [pow2_eq, Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : (c1 * x) * (c1 * x) = (c1 * c1) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x c1 x, ← Int.mul_assoc]
  have h2 : (c1 * x) * (c2 * y) = (c1 * c2) * (x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm x c2 y, ← Int.mul_assoc]
  have h3 : (c2 * y) * (c1 * x) = (c1 * c2) * (x * y) := by
    rw [Int.mul_comm (c2 * y) (c1 * x), h2]
  have h4 : (c2 * y) * (c2 * y) = (c2 * c2) * (y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y c2 y, ← Int.mul_assoc]
  have h23 : (2 * c1 * c2) * (x * y) = 2 * ((c1 * c2) * (x * y)) := by
    rw [Int.mul_assoc 2 c1 c2, Int.mul_assoc 2 (c1 * c2)]
  rw [h1, h2, h3, h4, h23]
  omega

private theorem linear_sub_sq (c1 c2 x y : Int) :
    (c1 * x - c2 * y) ^ 2 = (c1 * c1) * (x * x) - (2 * c1 * c2) * (x * y) + (c2 * c2) * (y * y) := by
  have hs : c1 * x - c2 * y = c1 * x + (-c2) * y := by rw [Int.neg_mul]; omega
  rw [hs, linear_sq c1 (-c2) x y]
  have h1 : (-c2) * (-c2) = c2 * c2 := Int.neg_mul_neg c2 c2
  have h2 : 2 * c1 * (-c2) = -(2 * c1 * c2) := Int.mul_neg (2 * c1) c2
  rw [h1, h2, Int.neg_mul]
  omega

private theorem mul_lin_quad (a b p q r x y : Int) :
    (a * x + b * y) * (p * (x * x) + q * (x * y) + r * (y * y)) =
    (a * p) * (x * x * x) + (a * q + b * p) * (x * x * y) +
    (a * r + b * q) * (x * y * y) + (b * r) * (y * y * y) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have m1 : (a * x) * (p * (x * x)) = (a * p) * (x * x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x p (x * x), ← Int.mul_assoc, Int.mul_assoc x x x]
  have m2 : (a * x) * (q * (x * y)) = (a * q) * (x * x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm x q (x * y), ← Int.mul_assoc, Int.mul_assoc x x y]
  have m3 : (a * x) * (r * (y * y)) = (a * r) * (x * y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm x r (y * y), ← Int.mul_assoc, Int.mul_assoc x y y]
  have m4 : (b * y) * (p * (x * x)) = (b * p) * (x * x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y p (x * x), ← Int.mul_assoc, Int.mul_comm y (x * x)]
  have m5 : (b * y) * (q * (x * y)) = (b * q) * (x * y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y q (x * y), ← Int.mul_assoc, Int.mul_left_comm y x y, Int.mul_assoc x y y]
  have m6 : (b * y) * (r * (y * y)) = (b * r) * (y * y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y r (y * y), ← Int.mul_assoc, Int.mul_assoc y y y]
  rw [m1, m2, m3, m4, m5, m6, Int.add_mul (a * q) (b * p), Int.add_mul (a * r) (b * q)]
  omega

-- ============================================================================
-- Constructive proofs of the 3 `t = 1` Rotated Legendre theorems
-- ============================================================================

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.legendre_t1_chamberA_le_7_12`. -/
theorem legendre_t1_chamberA_le_7_12 (t D : Int) (ht : 0 ≤ t) (h4t : 4 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D + 24 * t * D ^ 2 + 2 * D ^ 3 ≤ 7 * D ^ 3 := by
  have hquad : 2 * (4 * t - D) ^ 2 + 12 * (t * D) + 3 * D ^ 2 =
      32 * (t * t) + (-4) * (t * D) + 5 * (D * D) := by
    have hs : 4 * t - D = 4 * t - 1 * D := by omega
    rw [hs, linear_sub_sq 4 1 t D, pow2_eq D]
    omega
  have hlin : D - 4 * t = (-4) * t + 1 * D := by omega
  have hprod_eq :
      (D - 4 * t) * (2 * (4 * t - D) ^ 2 + 12 * (t * D) + 3 * D ^ 2) =
      (-128) * (t * t * t) + 48 * (t * t * D) + (-24) * (t * D * D) + 5 * (D * D * D) := by
    rw [hlin, hquad, mul_lin_quad (-4) 1 32 (-4) 5 t D]
    rfl
  have hlhs_eq :
      7 * D ^ 3 - (128 * t ^ 3 - 48 * t ^ 2 * D + 24 * t * D ^ 2 + 2 * D ^ 3) =
      (-128) * (t * t * t) + 48 * (t * t * D) + (-24) * (t * D * D) + 5 * (D * D * D) := by
    rw [pow3_eq t, pow3_eq D, pow2_eq t, pow2_eq D]
    have e1 : 48 * (t * t) * D = 48 * (t * t * D) := Int.mul_assoc 48 (t * t) D
    have e2 : 24 * t * (D * D) = 24 * (t * D * D) := by
      rw [Int.mul_assoc 24 t (D * D), ← Int.mul_assoc t D D]
    rw [e1, e2]
    omega
  have h1 : 0 ≤ D - 4 * t := by omega
  have hsq1 : 0 ≤ (4 * t - D) ^ 2 := sq_nonneg_int (4 * t - D)
  have hsqD : 0 ≤ D ^ 2 := sq_nonneg_int D
  have htD : 0 ≤ t * D := Int.mul_nonneg ht (by omega)
  have h2 : 0 ≤ 2 * (4 * t - D) ^ 2 + 12 * (t * D) + 3 * D ^ 2 := by omega
  have hprod := Int.mul_nonneg h1 h2
  rw [hprod_eq] at hprod
  omega

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.legendre_t1_chamberB_le_7_12`. -/
theorem legendre_t1_chamberB_le_7_12 (t D : Int) (hlo : D ≤ 4 * t) (hhi : 2 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D - 24 * t * D ^ 2 + 14 * D ^ 3 ≤ 7 * D ^ 3 := by
  have hquad : (D - 2 * t) * (7 * D + 18 * t) + 4 * t ^ 2 =
      (-32) * (t * t) + 4 * (t * D) + 7 * (D * D) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, pow2_eq t]
    have e1 : D * (7 * D) = 7 * (D * D) := by rw [Int.mul_left_comm]
    have e2 : D * (18 * t) = 18 * (t * D) := by rw [Int.mul_left_comm, Int.mul_comm D t]
    have e3 : 2 * t * (7 * D) = 14 * (t * D) := by
      rw [Int.mul_assoc, Int.mul_left_comm t 7 D, ← Int.mul_assoc]; rfl
    have e4 : 2 * t * (18 * t) = 36 * (t * t) := by
      rw [Int.mul_assoc, Int.mul_left_comm t 18 t, ← Int.mul_assoc]; rfl
    rw [e1, e2, e3, e4]
    omega
  have hlin : 4 * t - D = 4 * t + (-1) * D := by omega
  have hprod_eq :
      (4 * t - D) * ((D - 2 * t) * (7 * D + 18 * t) + 4 * t ^ 2) =
      (-128) * (t * t * t) + 48 * (t * t * D) + 24 * (t * D * D) + (-7) * (D * D * D) := by
    rw [hlin, hquad, mul_lin_quad 4 (-1) (-32) 4 7 t D]
    rfl
  have hlhs_eq :
      7 * D ^ 3 - (128 * t ^ 3 - 48 * t ^ 2 * D - 24 * t * D ^ 2 + 14 * D ^ 3) =
      (-128) * (t * t * t) + 48 * (t * t * D) + 24 * (t * D * D) + (-7) * (D * D * D) := by
    rw [pow3_eq t, pow3_eq D, pow2_eq t, pow2_eq D]
    have e1 : 48 * (t * t) * D = 48 * (t * t * D) := Int.mul_assoc 48 (t * t) D
    have e2 : 24 * t * (D * D) = 24 * (t * D * D) := by
      rw [Int.mul_assoc 24 t (D * D), ← Int.mul_assoc t D D]
    rw [e1, e2]
    omega
  have h1 : 0 ≤ 4 * t - D := by omega
  have h2a : 0 ≤ (D - 2 * t) * (7 * D + 18 * t) := Int.mul_nonneg (by omega) (by omega)
  have hsqt : 0 ≤ t ^ 2 := sq_nonneg_int t
  have h2 : 0 ≤ (D - 2 * t) * (7 * D + 18 * t) + 4 * t ^ 2 := by omega
  have hprod := Int.mul_nonneg h1 h2
  rw [hprod_eq] at hprod
  omega

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.legendre_t1_witness_ge_7_12`. -/
theorem legendre_t1_witness_ge_7_12 (d D : Int) (hd : 0 ≤ d) (hD : 0 < D) :
    7 * D ^ 3 ≤ 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3 ∧
    (0 < d → 7 * D ^ 3 < 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3) := by
  have hsqd : 0 ≤ d ^ 2 := sq_nonneg_int d
  have hsqdD : 0 ≤ d ^ 2 * D := Int.mul_nonneg hsqd (by omega)
  have hcubed : 0 ≤ d ^ 3 := by
    rw [Int.pow_succ]
    exact Int.mul_nonneg hsqd hd
  have h48 : 48 * d ^ 2 * D = 48 * (d ^ 2 * D) := Int.mul_assoc 48 (d ^ 2) D
  constructor
  · omega
  · intro hdpos
    have hpos1 : 0 < d ^ 2 := sq_pos_int (by omega)
    have hpos2 : 0 < d ^ 2 * D := Int.mul_pos hpos1 hD
    omega

-- ============================================================================
-- Constructive `ℤ[√71]` helpers and proofs of the 2 `t = 2` Legendre theorems
-- ============================================================================

private theorem q71_sq_norm (a b : Int) :
    (a * a + 71 * b * b) ^ 2 - 71 * (a * b + b * a) ^ 2 = (a ^ 2 - 71 * b ^ 2) ^ 2 := by
  have h1 : a * a + 71 * b * b = 1 * (a ^ 2) + 71 * (b ^ 2) := by
    rw [pow2_eq a, pow2_eq b, Int.one_mul, Int.mul_assoc 71 b b]
  have h2 : a ^ 2 - 71 * b ^ 2 = 1 * (a ^ 2) - 71 * (b ^ 2) := by rw [Int.one_mul]
  have h3 : (a * b + b * a) ^ 2 = 4 * (a ^ 2 * b ^ 2) := by
    have hab : a * b + b * a = 2 * (a * b) := by rw [Int.mul_comm b a]; omega
    rw [hab, mul_pow2, mul_pow2, pow2_eq 2]; rfl
  rw [h1, linear_sq 1 71 (a ^ 2) (b ^ 2), h2, linear_sub_sq 1 71 (a ^ 2) (b ^ 2), h3]
  omega

private theorem q71_brahmagupta (xa xb ya yb : Int) :
    (xa * ya + 71 * xb * yb) ^ 2 - 71 * (xa * yb + xb * ya) ^ 2 =
    (xa ^ 2 - 71 * xb ^ 2) * (ya ^ 2 - 71 * yb ^ 2) := by
  have hA : (xa * ya + 71 * xb * yb) ^ 2 =
      (xa ^ 2 * ya ^ 2) + 142 * ((xa * xb) * (ya * yb)) + 5041 * (xb ^ 2 * yb ^ 2) := by
    have h0 : xa * ya + 71 * xb * yb = 1 * (xa * ya) + 71 * (xb * yb) := by
      rw [Int.one_mul, Int.mul_assoc 71 xb yb]
    rw [h0, linear_sq 1 71 (xa * ya) (xb * yb)]
    have e1 : (xa * ya) * (xa * ya) = xa ^ 2 * ya ^ 2 := by rw [← pow2_eq, mul_pow2]
    have e2 : (xb * yb) * (xb * yb) = xb ^ 2 * yb ^ 2 := by rw [← pow2_eq, mul_pow2]
    have e3 : (xa * ya) * (xb * yb) = (xa * xb) * (ya * yb) := by
      rw [Int.mul_assoc, Int.mul_left_comm ya xb yb, ← Int.mul_assoc]
    rw [e1, e2, e3]
    omega
  have hB : (xa * yb + xb * ya) ^ 2 =
      (xa ^ 2 * yb ^ 2) + 2 * ((xa * xb) * (ya * yb)) + (xb ^ 2 * ya ^ 2) := by
    have h0 : xa * yb + xb * ya = 1 * (xa * yb) + 1 * (xb * ya) := by
      rw [Int.one_mul, Int.one_mul]
    rw [h0, linear_sq 1 1 (xa * yb) (xb * ya)]
    have e1 : (xa * yb) * (xa * yb) = xa ^ 2 * yb ^ 2 := by rw [← pow2_eq, mul_pow2]
    have e2 : (xb * ya) * (xb * ya) = xb ^ 2 * ya ^ 2 := by rw [← pow2_eq, mul_pow2]
    have e3 : (xa * yb) * (xb * ya) = (xa * xb) * (ya * yb) := by
      rw [Int.mul_assoc, Int.mul_left_comm yb xb ya, ← Int.mul_assoc, Int.mul_comm yb ya]
    rw [e1, e2, e3]
    omega
  have hR : (xa ^ 2 - 71 * xb ^ 2) * (ya ^ 2 - 71 * yb ^ 2) =
      (xa ^ 2 * ya ^ 2) - 71 * (xa ^ 2 * yb ^ 2) - 71 * (xb ^ 2 * ya ^ 2) +
      5041 * (xb ^ 2 * yb ^ 2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : xa ^ 2 * (71 * yb ^ 2) = 71 * (xa ^ 2 * yb ^ 2) := by rw [Int.mul_left_comm]
    have e2 : 71 * xb ^ 2 * ya ^ 2 = 71 * (xb ^ 2 * ya ^ 2) := Int.mul_assoc 71 (xb ^ 2) (ya ^ 2)
    have e3 : 71 * xb ^ 2 * (71 * yb ^ 2) = 5041 * (xb ^ 2 * yb ^ 2) := by
      rw [Int.mul_assoc, Int.mul_left_comm (xb ^ 2) 71 (yb ^ 2), ← Int.mul_assoc]; rfl
    rw [e1, e2, e3]
    omega
  rw [hA, hB, hR]
  omega

private theorem q71_sq_nonneg_a (x : Q71) :
    0 ≤ (Q71.sq x).a ∧
    (0 ≤ (Q71.sq x).b ∨ ((Q71.sq x).b < 0 ∧ 71 * (Q71.sq x).b ^ 2 ≤ (Q71.sq x).a ^ 2)) := by
  simp only [Q71.sq, Q71.mul]
  have h1 : 0 ≤ x.a ^ 2 := sq_nonneg_int x.a
  have h2 : 0 ≤ x.b ^ 2 := sq_nonneg_int x.b
  have ha_eq : x.a * x.a + 71 * x.b * x.b = x.a ^ 2 + 71 * x.b ^ 2 := by
    rw [pow2_eq x.a, pow2_eq x.b, Int.mul_assoc 71 x.b x.b]
  refine ⟨by omega, ?_⟩
  by_cases hb : 0 ≤ x.a * x.b + x.b * x.a
  · exact Or.inl hb
  · right
    refine ⟨by omega, ?_⟩
    have hid := q71_sq_norm x.a x.b
    have hsq : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) ^ 2 := sq_nonneg_int (x.a ^ 2 - 71 * x.b ^ 2)
    omega

private theorem q71_sq_mul_pos_both (z y : Q71) (hy1 : 0 ≤ y.a) (hy2 : 0 ≤ y.b) :
    Q71.Nonneg (Q71.mul (Q71.sq z) y) := by
  have hx := q71_sq_nonneg_a z
  let x := Q71.sq z
  change 0 ≤ x.a ∧ (0 ≤ x.b ∨ (x.b < 0 ∧ 71 * x.b ^ 2 ≤ x.a ^ 2)) at hx
  change Q71.Nonneg (Q71.mul x y)
  unfold Q71.mul Q71.Nonneg
  dsimp only
  rcases hx with ⟨hxa, hxb_or⟩
  rcases hxb_or with hxb | ⟨hxb, hdom⟩
  · left
    have p1 := Int.mul_nonneg hxa hy1
    have p2 := Int.mul_nonneg hxb hy2
    have p3 := Int.mul_nonneg hxa hy2
    have p4 := Int.mul_nonneg hxb hy1
    have h71 : 71 * x.b * y.b = 71 * (x.b * y.b) := Int.mul_assoc 71 x.b y.b
    exact ⟨by omega, by omega⟩
  · have hnorm := q71_brahmagupta x.a x.b y.a y.b
    have hxb2_pos : 0 < x.b ^ 2 := sq_pos_int (by omega)
    by_cases hya : 0 ≤ x.a * y.a + 71 * x.b * y.b
    · by_cases hyb : 0 ≤ x.a * y.b + x.b * y.a
      · exact Or.inl ⟨hya, hyb⟩
      · right; left
        refine ⟨hya, by omega, ?_⟩
        have hlt : x.a * y.b ≤ (-x.b) * y.a := by
          rw [Int.neg_mul]; omega
        have hsq_ab := sq_le_sq_of_nonneg (Int.mul_nonneg hxa hy2) hlt
        have he1 : (x.a * y.b) ^ 2 = x.a ^ 2 * y.b ^ 2 := mul_pow2 x.a y.b
        have he2 : ((-x.b) * y.a) ^ 2 = x.b ^ 2 * y.a ^ 2 := by
          rw [mul_pow2, neg_pow2]
        have hmul1 : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) * y.b ^ 2 :=
          Int.mul_nonneg (by omega) (sq_nonneg_int y.b)
        have he3 : (x.a ^ 2 - 71 * x.b ^ 2) * y.b ^ 2 =
            x.a ^ 2 * y.b ^ 2 - 71 * (x.b ^ 2 * y.b ^ 2) := by
          rw [Int.sub_mul, Int.mul_assoc 71 (x.b ^ 2) (y.b ^ 2)]
        have h3 : 0 ≤ x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2) := by
          have : x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2) =
              x.b ^ 2 * y.a ^ 2 - 71 * (x.b ^ 2 * y.b ^ 2) := by
            rw [Int.mul_sub, Int.mul_left_comm (x.b ^ 2) 71 (y.b ^ 2)]
          omega
        have hy_dom : 71 * y.b ^ 2 ≤ y.a ^ 2 := by
          by_cases hbad : y.a ^ 2 < 71 * y.b ^ 2
          · have hneg := Int.mul_pos hxb2_pos (by omega : 0 < 71 * y.b ^ 2 - y.a ^ 2)
            have : x.b ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) =
                -(x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2)) := by
              rw [Int.mul_sub, Int.mul_sub]; omega
            omega
          · omega
        have hp := Int.mul_nonneg (by omega : 0 ≤ x.a ^ 2 - 71 * x.b ^ 2) (by omega : 0 ≤ y.a ^ 2 - 71 * y.b ^ 2)
        omega
    · right; right
      have hlt : x.a * y.a ≤ 71 * (-x.b) * y.b := by
        rw [Int.mul_neg, Int.neg_mul]; omega
      have hsq_aa := sq_le_sq_of_nonneg (Int.mul_nonneg hxa hy1) hlt
      have he1 : (x.a * y.a) ^ 2 = x.a ^ 2 * y.a ^ 2 := mul_pow2 x.a y.a
      have he2 : (71 * (-x.b) * y.b) ^ 2 = 71 * (71 * (x.b ^ 2 * y.b ^ 2)) := by
        rw [mul_pow2, mul_pow2, neg_pow2, pow2_eq 71, Int.mul_assoc, Int.mul_assoc]
      have hmul1 : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) * y.a ^ 2 :=
        Int.mul_nonneg (by omega) (sq_nonneg_int y.a)
      have he3 : (x.a ^ 2 - 71 * x.b ^ 2) * y.a ^ 2 =
          x.a ^ 2 * y.a ^ 2 - 71 * (x.b ^ 2 * y.a ^ 2) := by
        rw [Int.sub_mul, Int.mul_assoc 71 (x.b ^ 2) (y.a ^ 2)]
      have h3 : 0 ≤ (71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) := by
        have : (71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) =
            71 * (71 * (x.b ^ 2 * y.b ^ 2)) - 71 * (x.b ^ 2 * y.a ^ 2) := by
          rw [Int.mul_sub, Int.mul_assoc 71 (x.b ^ 2) (y.a ^ 2),
              Int.mul_assoc 71 (x.b ^ 2) (71 * y.b ^ 2),
              Int.mul_left_comm (x.b ^ 2) 71 (y.b ^ 2)]
        omega
      have hy_dom : y.a ^ 2 ≤ 71 * y.b ^ 2 := by
        by_cases hbad : 71 * y.b ^ 2 < y.a ^ 2
        · have hneg := Int.mul_pos (by omega : 0 < 71 * x.b ^ 2) (by omega : 0 < y.a ^ 2 - 71 * y.b ^ 2)
          have : (71 * x.b ^ 2) * (y.a ^ 2 - 71 * y.b ^ 2) =
              -((71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2)) := by
            rw [Int.mul_sub, Int.mul_sub]; omega
          omega
        · omega
      have hmul2 : 0 ≤ x.a ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) :=
        Int.mul_nonneg (sq_nonneg_int x.a) (by omega)
      have he4 : x.a ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) =
          71 * (x.a ^ 2 * y.b ^ 2) - x.a ^ 2 * y.a ^ 2 := by
        rw [Int.mul_sub, Int.mul_left_comm (x.a ^ 2) 71 (y.b ^ 2)]
      have hcomp_b : 0 ≤ x.a * y.b + x.b * y.a := by
        by_cases hneg : x.a * y.b + x.b * y.a < 0
        · have hlt2 : x.a * y.b < (-x.b) * y.a := by
            rw [Int.neg_mul]; omega
          have hsq2 := sq_lt_sq_of_nonneg (Int.mul_nonneg hxa hy2) hlt2
          have e1 : (x.a * y.b) ^ 2 = x.a ^ 2 * y.b ^ 2 := mul_pow2 x.a y.b
          have e2 : ((-x.b) * y.a) ^ 2 = x.b ^ 2 * y.a ^ 2 := by
            rw [mul_pow2, neg_pow2]
          omega
        · omega
      refine ⟨by omega, hcomp_b, ?_⟩
      have hp := Int.mul_nonneg (by omega : 0 ≤ x.a ^ 2 - 71 * x.b ^ 2) (by omega : 0 ≤ 71 * y.b ^ 2 - y.a ^ 2)
      have hnorm2 : 71 * (x.a * y.b + x.b * y.a) ^ 2 - (x.a * y.a + 71 * x.b * y.b) ^ 2 =
          (x.a ^ 2 - 71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) := by
        have hneg_rhs : (x.a ^ 2 - 71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) =
            -((x.a ^ 2 - 71 * x.b ^ 2) * (y.a ^ 2 - 71 * y.b ^ 2)) := by
          rw [Int.mul_sub, Int.mul_sub]; omega
        omega
      omega

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.legendre_t2_ridge_le_f2_star`. -/
theorem legendre_t2_ridge_le_f2_star (h D : Int) (h12 : 12 * h ≤ D) (hD : 0 < D) :
    Q71.Nonneg ⟨
      54388 * D ^ 3 - (10648000 * h ^ 3 - 3775200 * h ^ 2 * D + 399300 * h * D ^ 2 + 42350 * D ^ 3),
      142 * D ^ 3
    ⟩ := by
  let x : Q71 := ⟨220 * h - 26 * D, D⟩
  let y : Q71 := ⟨26 * D - 220 * h, 2 * D⟩
  have hfact :
      Q71.mul (Q71.sq x) y =
      ⟨54388 * D ^ 3 - (10648000 * h ^ 3 - 3775200 * h ^ 2 * D + 399300 * h * D ^ 2 + 42350 * D ^ 3),
       142 * D ^ 3⟩ := by
    simp only [Q71.mul, Q71.sq, x, y]
    let u := 220 * h - 26 * D
    change Q71.mk
      ((u * u + 71 * D * D) * (26 * D - 220 * h) + 71 * (u * D + D * u) * (2 * D))
      ((u * u + 71 * D * D) * (2 * D) + (u * D + D * u) * (26 * D - 220 * h)) = _
    have hnegu : 26 * D - 220 * h = -u := by dsimp [u]; omega
    have h2uD : u * D + D * u = 2 * (u * D) := by rw [Int.mul_comm D u]; omega
    rw [hnegu, h2uD]
    congr 1
    · have hu2 : u * u = 48400 * (h * h) + (-11440) * (h * D) + 676 * (D * D) := by
        rw [← pow2_eq u]
        dsimp [u]
        rw [linear_sub_sq 220 26 h D]
        omega
      have hu3 : (-u) * (u * u) =
          (-10648000) * (h * h * h) + 3775200 * (h * h * D) +
          (-446160) * (h * D * D) + 17576 * (D * D * D) := by
        have hlin : -u = (-220) * h + 26 * D := by dsimp [u]; omega
        rw [hlin, hu2, mul_lin_quad (-220) 26 48400 (-11440) 676 h D]
        rfl
      have hterm1 : (u * u + 71 * D * D) * (-u) = (-u) * (u * u) - 71 * (u * (D * D)) := by
        rw [Int.add_mul, Int.mul_comm (u * u) (-u), Int.mul_neg, Int.mul_assoc 71 D D,
            Int.mul_assoc 71 (D * D) u, Int.mul_comm (D * D) u]
        omega
      have hterm2 : 71 * (2 * (u * D)) * (2 * D) = 284 * (u * (D * D)) := by
        rw [← Int.mul_assoc 71 2 (u * D), Int.mul_assoc (71 * 2) (u * D) (2 * D),
            Int.mul_left_comm (u * D) 2 D, ← Int.mul_assoc (71 * 2) 2, Int.mul_assoc u D D]
        rfl
      have huD2 : u * (D * D) = 220 * (h * D * D) - 26 * (D * D * D) := by
        dsimp [u]
        rw [Int.sub_mul, Int.mul_assoc 220 h (D * D), ← Int.mul_assoc h D D,
            Int.mul_assoc 26 D (D * D), ← Int.mul_assoc D D D]
      rw [hterm1, hterm2, hu3, huD2, pow3_eq h, pow3_eq D, pow2_eq h, pow2_eq D]
      have e1 : 3775200 * (h * h) * D = 3775200 * (h * h * D) := Int.mul_assoc 3775200 (h * h) D
      have e2 : 399300 * h * (D * D) = 399300 * (h * D * D) := by
        rw [Int.mul_assoc 399300 h (D * D), ← Int.mul_assoc h D D]
      rw [e1, e2]
      omega
    · rw [Int.add_mul, pow3_eq D]
      have e1 : u * u * (2 * D) = 2 * (u * u * D) := by rw [Int.mul_left_comm, ← Int.mul_assoc]
      have e2 : 71 * D * D * (2 * D) = 142 * (D * D * D) := by
        rw [Int.mul_assoc 71 D D, Int.mul_assoc 71 (D * D) (2 * D),
            Int.mul_left_comm (D * D) 2 D, ← Int.mul_assoc 71 2]
        rfl
      have e3 : 2 * (u * D) * (-u) = -(2 * (u * u * D)) := by
        rw [Int.mul_neg, Int.mul_assoc 2 (u * D) u, Int.mul_comm (u * D) u, ← Int.mul_assoc u u D]
      rw [e1, e2, e3]
      omega
  rw [← hfact]
  exact q71_sq_mul_pos_both x y (by dsimp [y]; omega) (by dsimp [y]; omega)

/-- Constructive (`0 Classical.choice`) proof of `DeletionLabs.legendre_t2_witness_pos`. -/
theorem legendre_t2_witness_pos (d D : Int) (hd : 0 < d) (hD : 0 < D) :
    Q71.Pos ⟨
      (-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3,
      1176 * d * D ^ 2 + 2640 * d ^ 2 * D
    ⟩ := by
  unfold Q71.Pos
  dsimp only
  have hD2 : 0 < D ^ 2 := sq_pos_int (by omega)
  have hd2 : 0 < d ^ 2 := sq_pos_int (by omega)
  have hd3 : 0 < d ^ 3 := by
    rw [Int.pow_succ]
    exact Int.mul_pos hd2 hd
  have hdD2 : 0 < d * D ^ 2 := Int.mul_pos hd hD2
  have hd2D : 0 < d ^ 2 * D := Int.mul_pos hd2 hD
  have hb : 0 < 1176 * d * D ^ 2 + 2640 * d ^ 2 * D := by
    have e1 : 1176 * d * D ^ 2 = 1176 * (d * D ^ 2) := Int.mul_assoc 1176 d (D ^ 2)
    have e2 : 2640 * d ^ 2 * D = 2640 * (d ^ 2 * D) := Int.mul_assoc 2640 (d ^ 2) D
    omega
  by_cases ha : 0 ≤ (-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · right; right; right
    refine ⟨by omega, hb, ?_⟩
    let A := -((-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3)
    let B := 1176 * d * D ^ 2 + 2640 * d ^ 2 * D
    have hneg_a_bound : A < 1536 * (d * D ^ 2) := by
      have e1 : (-1536) * d * D ^ 2 = -(1536 * (d * D ^ 2)) := by
        rw [Int.mul_assoc (-1536) d (D ^ 2), Int.neg_mul]
      have e2 : 221760 * d ^ 2 * D = 221760 * (d ^ 2 * D) := Int.mul_assoc 221760 (d ^ 2) D
      dsimp [A]; omega
    have hb_lo : 1176 * (d * D ^ 2) < B := by
      have e1 : 1176 * d * D ^ 2 = 1176 * (d * D ^ 2) := Int.mul_assoc 1176 d (D ^ 2)
      have e2 : 2640 * d ^ 2 * D = 2640 * (d ^ 2 * D) := Int.mul_assoc 2640 (d ^ 2) D
      dsimp [B]; omega
    have hA_sq : A ^ 2 < (1536 * (d * D ^ 2)) ^ 2 :=
      sq_lt_sq_of_nonneg (by dsimp [A]; omega) hneg_a_bound
    have hB_sq : (1176 * (d * D ^ 2)) ^ 2 < B ^ 2 :=
      sq_lt_sq_of_nonneg (by omega) hb_lo
    have hgap : (1536 * (d * D ^ 2)) ^ 2 < 71 * (1176 * (d * D ^ 2)) ^ 2 := by
      have hm2 : 0 < (d * D ^ 2) ^ 2 := sq_pos_int (by omega)
      have he : 71 * (1176 * (d * D ^ 2)) ^ 2 - (1536 * (d * D ^ 2)) ^ 2 =
          95832000 * (d * D ^ 2) ^ 2 := by
        rw [mul_pow2 1176, mul_pow2 1536, ← Int.mul_assoc 71 (1176 ^ 2)]
        have c1 : 71 * (1176 : Int) ^ 2 = 98191296 := rfl
        have c2 : (1536 : Int) ^ 2 = 2359296 := rfl
        rw [c1, c2]
        omega
      omega
    have heA : ((-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3) ^ 2 = A ^ 2 := by
      dsimp [A]
      exact (neg_pow2 _).symm
    have heB : (1176 * d * D ^ 2 + 2640 * d ^ 2 * D) ^ 2 = B ^ 2 := rfl
    omega

end DeletionLabs.Constructive
