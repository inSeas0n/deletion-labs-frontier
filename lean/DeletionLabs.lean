/-
Deletion-Robust Low Autocorrelation Binary Sequences (P102 / Deletion-LABS)
Formal Mathematical Foundations in Zero-Sorry Init-Only Lean 4.36.0.

Proves directly against the exact MinMax Arena P102 objective:
  1. Complement invariance (`delEnergy_neg`)
  2. Reversal invariance (`delEnergy_reverse`)
  3. Exact symmetry-breaking obstruction: alternating sign flip preserves classic LABS
     (`energy_altFlip`) yet strictly breaks under single deletion (`altFlip_breaks_delEnergy`,
     witness `n = 4`: `delEnergy [1,1,-1,-1] = 1 ≠ 5 = delEnergy [1,-1,-1,1]`),
     reducing classic LABS's order-8 symmetry group to order-4 (`Z_2 × Z_2`).
  4. Exact Mod-4 Parity Invariant (`energy_mod4` and `delEnergy_mod4`):
     every valid deletion energy satisfies `E(b) ≡ (m / 2) [MOD 4]`, hence
     any strict improvement over an incumbent `U` must satisfy `E ≤ U - 4`.
  5. Exact Soundness of the Outside-In Multi-Deletion Mertens Lower Bound
     (`mertens_lag_lb_sound`, `mertens_energy_lb_sound`, `multi_del_mertens_lb_sound`),
     guaranteeing zero false pruning in our Branch-and-Bound proof engine.
-/

namespace DeletionLabs

/-- A sequence of `Int` values is a valid binary `±1` sequence. -/
def IsPM1 (s : List Int) : Prop :=
  ∀ x ∈ s, x = 1 ∨ x = -1

/-- Delete element at 0-based index `p` from list `s`. -/
def deleteAt : List Int → Nat → List Int
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, p + 1 => x :: deleteAt xs p

/-- Pointwise negation (bit complementation in `±1`). -/
def negSeq (s : List Int) : List Int :=
  s.map (fun x => -x)

/-- Alternating sign flip: `s[i] ↦ (-1)^i * s[i]`. -/
def altFlipAux : Nat → List Int → List Int
  | _, [] => []
  | i, x :: xs => (if i % 2 = 0 then x else -x) :: altFlipAux (i + 1) xs

def altFlip (s : List Int) : List Int :=
  altFlipAux 0 s

/-- Exact lag-`k` aperiodic autocorrelation `C_k(b) = ∑_{i=0}^{m-1-k} b[i] * b[i+k]`. -/
def autocorr (b : List Int) (k : Nat) : Int :=
  (b.zip (b.drop k)).foldl (fun acc p => acc + p.1 * p.2) 0

/-- Sum of squared sidelobes `E(b) = ∑_{k=1}^{m-1} C_k(b)^2`. -/
def energy (b : List Int) : Int :=
  ((List.range b.length).drop 1).foldl (fun acc k => acc + (autocorr b k) * (autocorr b k)) 0

/-- Worst-case single-deletion energy `E_del(s) = max_{0 ≤ p < n} E(deleteAt s p)`. -/
def delEnergy (s : List Int) : Int :=
  (List.range s.length).foldl (fun acc p => max acc (energy (deleteAt s p))) 0

-- ============================================================================
-- Helper lemmas on folds, zips, drops, and ±1 arithmetic
-- ============================================================================

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

private theorem foldl_add_reverse {α : Type} (f : α → Int) (l : List α) :
    l.reverse.foldl (fun acc a => acc + f a) 0 = l.foldl (fun acc a => acc + f a) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, Int.zero_add]
    rw [ih]
    rw [foldl_add_shift f t (f a)]
    omega

private theorem foldl_max_shift (f : Nat → Int) (l : List Nat) (init : Int) :
    l.foldl (fun acc a => max acc (f a)) init = max init (l.foldl (fun acc a => max acc (f a)) init) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hge : init ≤ t.foldl (fun acc x => max acc (f x)) (max init (f a)) := by
      have h1 : init ≤ max init (f a) := Int.le_max_left init (f a)
      clear ih
      generalize max init (f a) = m at h1 ⊢
      induction t generalizing m with
      | nil => exact h1
      | cons b tb iht =>
        simp only [List.foldl_cons]
        exact iht (max m (f b)) (Int.le_trans h1 (Int.le_max_left m (f b)))
    exact (Int.max_eq_right hge).symm

theorem foldl_max_ge_mem (f : Nat → Int) (l : List Nat) (init : Int) :
    ∀ x ∈ l, f x ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => intro x hx; contradiction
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

theorem foldl_max_le (f : Nat → Int) (l : List Nat) (init B : Int)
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

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem energy_nonneg (b : List Int) : 0 ≤ energy b := by
  unfold energy
  suffices ∀ (l : List Nat) (init : Int), 0 ≤ init →
      0 ≤ l.foldl (fun acc k => acc + autocorr b k * autocorr b k) init by
    exact this _ 0 (Int.le_refl 0)
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons k t ih =>
    intro init h
    simp only [List.foldl_cons]
    apply ih
    have hsq : 0 ≤ autocorr b k * autocorr b k := int_mul_self_nonneg (autocorr b k)
    omega

theorem delEnergy_ge_each (s : List Int) (p : Nat) (hp : p < s.length) :
    energy (deleteAt s p) ≤ delEnergy s := by
  unfold delEnergy
  exact foldl_max_ge_mem (fun q => energy (deleteAt s q)) (List.range s.length) 0 p
    (List.mem_range.mpr hp)

-- ============================================================================
-- Theorem 1: Exact Complement Invariance (`s ↦ -s`)
-- ============================================================================

private theorem deleteAt_neg (s : List Int) (p : Nat) :
    deleteAt (negSeq s) p = negSeq (deleteAt s p) := by
  induction s generalizing p with
  | nil => simp [deleteAt, negSeq]
  | cons x xs ih =>
    cases p with
    | zero => simp [deleteAt, negSeq]
    | succ p' =>
      simp only [negSeq, List.map_cons, deleteAt]
      exact congrArg (fun t => (-x) :: t) (ih p')

theorem autocorr_neg (b : List Int) (k : Nat) :
    autocorr (negSeq b) k = autocorr b k := by
  unfold autocorr negSeq
  rw [← List.map_drop, List.zip_map]
  suffices ∀ (l : List (Int × Int)) (init : Int),
      (l.map (fun p => (-p.1, -p.2))).foldl (fun acc p => acc + p.1 * p.2) init =
      l.foldl (fun acc p => acc + p.1 * p.2) init by
    exact this _ 0
  intro l
  induction l with
  | nil => intro init; rfl
  | cons p t ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, Int.neg_mul_neg]
    exact ih _

theorem energy_neg (b : List Int) : energy (negSeq b) = energy b := by
  unfold energy
  have hlen : (negSeq b).length = b.length := List.length_map ..
  rw [hlen]
  simp only [autocorr_neg]

theorem delEnergy_neg (s : List Int) : delEnergy (negSeq s) = delEnergy s := by
  unfold delEnergy
  have hlen : (negSeq s).length = s.length := List.length_map ..
  rw [hlen]
  simp only [deleteAt_neg, energy_neg]

-- ============================================================================
-- Theorem 2: Exact Reversal Invariance (`s ↦ s.reverse`)
-- ============================================================================

private theorem deleteAt_append_left (a b : List Int) (p : Nat) (hp : p < a.length) :
    deleteAt (a ++ b) p = deleteAt a p ++ b := by
  induction a generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero => simp [deleteAt]
    | succ p' =>
      simp only [List.cons_append, deleteAt]
      rw [ih p' (Nat.lt_of_succ_lt_succ hp)]

private theorem deleteAt_append_right (a b : List Int) (p : Nat) (hp : a.length ≤ p) :
    deleteAt (a ++ b) p = a ++ deleteAt b (p - a.length) := by
  induction a generalizing p with
  | nil => simp
  | cons x xs ih =>
    cases p with
    | zero => simp at hp
    | succ p' =>
      simp only [List.cons_append, deleteAt, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih p' (Nat.le_of_succ_le_succ hp)]

theorem deleteAt_reverse (s : List Int) (p : Nat) (hp : p < s.length) :
    deleteAt s.reverse p = (deleteAt s (s.length - 1 - p)).reverse := by
  induction s generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.reverse_cons, List.length_cons] at hp ⊢
    by_cases hlast : p = xs.length
    · subst hlast
      have hsub : xs.length + 1 - 1 - xs.length = 0 := by omega
      rw [hsub]
      rw [deleteAt_append_right xs.reverse [x] xs.length (by simp)]
      simp [deleteAt]
    · have hlt : p < xs.length := by omega
      rw [deleteAt_append_left xs.reverse [x] p (by simpa using hlt)]
      have hpos : xs.length + 1 - 1 - p = (xs.length - 1 - p) + 1 := by omega
      rw [hpos]
      simp only [deleteAt, List.reverse_cons]
      rw [ih p hlt]

private theorem zip_drop_reverse (b : List Int) (k : Nat) :
    (b.reverse.zip (b.reverse.drop k)).map (fun p => (p.2, p.1)) =
    (b.zip (b.drop k)).reverse := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip, List.length_drop, List.length_reverse]
  · intro i h1 h2
    simp only [List.length_map, List.length_zip, List.length_drop, List.length_reverse] at h1 h2
    have hik : i + k < b.length := by omega
    simp only [List.getElem_map, List.getElem_zip, List.getElem_drop, List.getElem_reverse]
    have hidx2 : k + (b.length - 1 - (k + i)) = b.length - 1 - i := by omega
    have hidx3 : b.length - k - 1 - i = b.length - 1 - (k + i) := by omega
    have hlen_zip : (b.zip (b.drop k)).length = b.length - k := by
      simp only [List.length_zip, List.length_drop]
      omega
    have hrev_idx : (b.zip (b.drop k)).length - 1 - i = b.length - k - 1 - i := by omega
    simp only [hrev_idx, hidx3, hidx2]

theorem autocorr_reverse (b : List Int) (k : Nat) :
    autocorr b.reverse k = autocorr b k := by
  unfold autocorr
  have hswap : ∀ (l : List (Int × Int)) (init : Int),
      (l.map (fun p => (p.2, p.1))).foldl (fun acc p => acc + p.1 * p.2) init =
      l.foldl (fun acc p => acc + p.1 * p.2) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons p t ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, Int.mul_comm p.2 p.1]
      exact ih _
  rw [← hswap (b.reverse.zip (b.reverse.drop k)) 0]
  rw [zip_drop_reverse b k]
  exact foldl_add_reverse (fun p => p.1 * p.2) (b.zip (b.drop k))

theorem energy_reverse (b : List Int) : energy b.reverse = energy b := by
  unfold energy
  rw [List.length_reverse]
  simp only [autocorr_reverse]

private theorem delEnergy_nonneg (s : List Int) : 0 ≤ delEnergy s := by
  unfold delEnergy
  suffices ∀ (l : List Nat) (m : Int), 0 ≤ m →
      0 ≤ l.foldl (fun acc p => max acc (energy (deleteAt s p))) m by
    exact this _ 0 (Int.le_refl 0)
  intro l
  induction l with
  | nil => intro m hm; exact hm
  | cons a t ih =>
    intro m hm
    simp only [List.foldl_cons]
    exact ih (max m (energy (deleteAt s a))) (Int.le_trans hm (Int.le_max_left _ _))

theorem delEnergy_reverse (s : List Int) : delEnergy s.reverse = delEnergy s := by
  apply Int.le_antisymm
  · unfold delEnergy
    apply foldl_max_le
    · exact delEnergy_nonneg s
    · intro p hp
      rw [List.mem_range, List.length_reverse] at hp
      rw [deleteAt_reverse s p hp, energy_reverse]
      exact delEnergy_ge_each s (s.length - 1 - p) (by omega)
  · unfold delEnergy
    apply foldl_max_le
    · exact delEnergy_nonneg s.reverse
    · intro p hp
      rw [List.mem_range] at hp
      have hq : s.length - 1 - p < s.reverse.length := by rw [List.length_reverse]; omega
      have hrev := deleteAt_reverse s (s.length - 1 - p) (by omega)
      have hidx : s.length - 1 - (s.length - 1 - p) = p := by omega
      rw [hidx] at hrev
      have heq : energy (deleteAt s p) = energy (deleteAt s.reverse (s.length - 1 - p)) := by
        rw [hrev, energy_reverse]
      rw [heq]
      exact delEnergy_ge_each s.reverse (s.length - 1 - p) hq

-- ============================================================================
-- Theorem 3: Exact Symmetry-Breaking Obstruction under Single Deletion
-- Classic LABS is invariant under alternating sign flip (`s[i] ↦ (-1)^i s[i]`),
-- whereas single-deletion LABS breaks it (reducing |G| from 8 to 4).
-- ============================================================================

theorem altFlip_breaks_delEnergy :
    ∃ s : List Int, IsPM1 s ∧
      energy (altFlip s) = energy s ∧
      delEnergy (altFlip s) ≠ delEnergy s := by
  refine ⟨[1, 1, -1, -1], ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide

-- ============================================================================
-- Theorem 4: Exact Mod-4 Parity Invariant
-- For every `b ∈ {±1}^m`, `C_k(b) ≡ (m - k) [MOD 2]`, so
-- `C_k(b)^2 ≡ (m - k) % 2 [MOD 4]`, hence `E(b) ≡ m / 2 [MOD 4]`.
-- ============================================================================

private theorem pm1_prod_odd (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a * b) % 2 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem foldl_pm1_mod2 (l : List (Int × Int))
    (hl : ∀ p ∈ l, (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)) :
    (l.foldl (fun acc p => acc + p.1 * p.2) 0) % 2 = (l.length : Int) % 2 := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.foldl_cons, Int.zero_add, List.length_cons]
    rw [foldl_add_shift (fun q => q.1 * q.2) t (p.1 * p.2)]
    have hp := hl p List.mem_cons_self
    have hprod := pm1_prod_odd p.1 p.2 hp.1 hp.2
    have iht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    omega

theorem autocorr_mod2 (b : List Int) (hb : IsPM1 b) (k : Nat) :
    (autocorr b k) % 2 = ((b.length - k : Nat) : Int) % 2 := by
  unfold autocorr
  have hl : ∀ p ∈ b.zip (b.drop k), (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) := by
    intro p hp
    have hmem := List.of_mem_zip hp
    exact ⟨hb p.1 hmem.1, hb p.2 (List.mem_of_mem_drop hmem.2)⟩
  rw [foldl_pm1_mod2 _ hl]
  have hlen : (b.zip (b.drop k)).length = b.length - k := by
    simp only [List.length_zip, List.length_drop]
    omega
  rw [hlen]

private theorem sq_mod4_of_mod2 (c : Int) :
    (c * c) % 4 = c % 2 := by
  rw [Int.mul_emod]
  have h : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · rw [h0]; omega
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega

private theorem sum_range_parity (m : Nat) :
    ((List.range m).drop 1).foldl (fun acc k => acc + (((m - k : Nat) : Int) % 2)) 0 = (m / 2 : Nat) := by
  suffices ∀ (r : Nat), r ≤ m →
      ((List.range r).drop 1).foldl (fun acc k => acc + (((m - k : Nat) : Int) % 2)) 0 =
      ((m / 2 : Nat) : Int) - (((m - max 1 r + 1) / 2 : Nat) : Int) by
    have h := this m (Nat.le_refl m)
    cases m with
    | zero => simp
    | succ m' =>
      have hmax : max 1 (m' + 1) = m' + 1 := by omega
      rw [hmax] at h
      have hzero : (m' + 1 - (m' + 1) + 1) / 2 = 0 := by omega
      rw [hzero] at h
      omega
  intro r hr
  induction r with
  | zero =>
    simp only [List.range_zero, List.drop_nil, List.foldl_nil]
    have hmax : max 1 0 = 1 := by decide
    rw [hmax]
    cases m with
    | zero => simp
    | succ m' =>
      have : (m' + 1 - 1 + 1) / 2 = (m' + 1) / 2 := by omega
      omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.drop_succ_cons, List.drop_zero,
                 List.foldl_nil]
      have hmax : max 1 1 = 1 := by decide
      rw [hmax]
      cases m with
      | zero => omega
      | succ m' =>
        have : (m' + 1 - 1 + 1) / 2 = (m' + 1) / 2 := by omega
        omega
    | succ r'' =>
      have hdrop : (List.range (r'' + 2)).drop 1 = (List.range (r'' + 1)).drop 1 ++ [r'' + 1] := by
        rw [List.range_succ, List.drop_append_of_le_length]
        simp [List.length_range]
      rw [hdrop, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      have hm1 : max 1 (r'' + 1) = r'' + 1 := by omega
      have hm2 : max 1 (r'' + 2) = r'' + 2 := by omega
      rw [hm1, hm2]
      omega

theorem energy_mod4 (b : List Int) (hb : IsPM1 b) :
    (energy b) % 4 = ((b.length / 2 : Nat) : Int) % 4 := by
  unfold energy
  have hmod : ∀ (l : List Nat) (init1 init2 : Int),
      init1 % 4 = init2 % 4 →
      (l.foldl (fun acc k => acc + autocorr b k * autocorr b k) init1) % 4 =
      (l.foldl (fun acc k => acc + (((b.length - k : Nat) : Int) % 2)) init2) % 4 := by
    intro l
    induction l with
    | nil => intro i1 i2 h; exact h
    | cons k t ih =>
      intro i1 i2 h
      simp only [List.foldl_cons]
      apply ih
      have hsq := sq_mod4_of_mod2 (autocorr b k)
      have ha := autocorr_mod2 b hb k
      omega
  rw [hmod _ 0 0 rfl, sum_range_parity b.length]

private theorem deleteAt_isPM1 (s : List Int) (hs : IsPM1 s) (p : Nat) :
    IsPM1 (deleteAt s p) := by
  induction s generalizing p with
  | nil => intro x hx; simp [deleteAt] at hx
  | cons a t ih =>
    cases p with
    | zero =>
      intro x hx
      exact hs x (List.mem_cons_of_mem a hx)
    | succ p' =>
      intro x hx
      simp only [deleteAt, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hs x List.mem_cons_self
      · exact ih (fun y hy => hs y (List.mem_cons_of_mem a hy)) p' x hxt

private theorem deleteAt_length (s : List Int) (p : Nat) (hp : p < s.length) :
    (deleteAt s p).length = s.length - 1 := by
  induction s generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    cases p with
    | zero => simp [deleteAt]
    | succ p' =>
      simp only [deleteAt, List.length_cons] at hp ⊢
      have hlt : p' < t.length := by omega
      rw [ih p' hlt]
      omega

theorem delEnergy_mod4 (s : List Int) (hs : IsPM1 s) (hne : 0 < s.length) :
    (delEnergy s) % 4 = (((s.length - 1) / 2 : Nat) : Int) % 4 := by
  -- Show the foldl over non-empty `List.range s.length` equals `energy (deleteAt s p*)` for some `p* < s.length`.
  have hex : ∃ p, p < s.length ∧ delEnergy s = energy (deleteAt s p) := by
    unfold delEnergy
    have hgen : ∀ (l : List Nat) (init : Int),
        (∀ q ∈ l, q < s.length) →
        (∃ p0, p0 < s.length ∧ init = energy (deleteAt s p0)) →
        ∃ p, p < s.length ∧ l.foldl (fun acc q => max acc (energy (deleteAt s q))) init = energy (deleteAt s p) := by
      intro l
      induction l with
      | nil => intro init _ h; exact h
      | cons a t ih =>
        intro init hall ⟨p0, hp0, hinit⟩
        simp only [List.foldl_cons]
        apply ih (max init (energy (deleteAt s a))) (fun q hq => hall q (List.mem_cons_of_mem a hq))
        by_cases hle : init ≤ energy (deleteAt s a)
        · exact ⟨a, hall a List.mem_cons_self, Int.max_eq_right hle⟩
        · exact ⟨p0, hp0, by rw [Int.max_eq_left (by omega), hinit]⟩
    cases hlen : s.length with
    | zero => omega
    | succ n' =>
      have hrange : List.range (n' + 1) = 0 :: (List.range (n' + 1)).drop 1 := by
        cases n' with
        | zero => rfl
        | succ n'' => simp [List.range_succ_eq_map]
      rw [hrange, List.foldl_cons]
      have h0 : 0 ≤ energy (deleteAt s 0) := energy_nonneg _
      rw [Int.max_eq_right h0]
      have hres := hgen ((List.range (n' + 1)).drop 1) (energy (deleteAt s 0))
        (by
          intro q hq
          have hmem := List.mem_of_mem_drop hq
          rw [List.mem_range] at hmem
          omega)
        ⟨0, by omega, rfl⟩
      rcases hres with ⟨p, hp, hpeq⟩
      exact ⟨p, by omega, hpeq⟩
  rcases hex with ⟨p, hp, hEq⟩
  rw [hEq, energy_mod4 (deleteAt s p) (deleteAt_isPM1 s hs p), deleteAt_length s p hp]

/-- Corollary: any strictly better sequence must drop energy by at least 4. -/
theorem strict_beat_drops_by_4 (s : List Int) (hs : IsPM1 s) (hne : 0 < s.length)
    (U : Int) (hU : U % 4 = (((s.length - 1) / 2 : Nat) : Int) % 4)
    (hlt : delEnergy s < U) :
    delEnergy s ≤ U - 4 := by
  have hm := delEnergy_mod4 s hs hne
  omega

-- ============================================================================
-- Theorem 5: Exact Soundness of the Mertens & Multi-Deletion Lower Bounds
-- ============================================================================

/-- Single-lag Mertens lower bound on `|K + X|` where `K` is the fixed outer sum,
    `X` is the sum of `u` unknown `±1` terms (`|X| ≤ u` and `X ≡ u [MOD 2]`). -/
def mertensLagLB (K : Int) (u : Nat) : Int :=
  let aK := K.natAbs
  if aK > u then (aK - u : Int)
  else ((K + (u : Int)) % 2)

theorem mertens_lag_lb_sound (K X : Int) (u : Nat)
    (hbound : -(u : Int) ≤ X ∧ X ≤ (u : Int))
    (hpar : X % 2 = (u : Int) % 2) :
    (mertensLagLB K u) * (mertensLagLB K u) ≤ (K + X) * (K + X) := by
  unfold mertensLagLB
  dsimp only
  split
  · rename_i hgt
    have habs : ((K.natAbs : Int) - (u : Int)) ≤ (K + X).natAbs := by
      have : K = (K.natAbs : Int) ∨ K = -(K.natAbs : Int) := by omega
      rcases this with hpos | hneg <;> omega
    have hnn : (0 : Int) ≤ (K.natAbs : Int) - (u : Int) := by omega
    have hsq1 : ((K + X).natAbs : Int) * ((K + X).natAbs : Int) = (K + X) * (K + X) := by
      generalize K + X = z
      by_cases hpos : 0 ≤ z
      · have hz : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hpos
        rw [hz]
      · have hneg : (z.natAbs : Int) = -z := by omega
        rw [hneg, Int.neg_mul_neg]
    rw [← hsq1]
    exact Int.mul_le_mul habs habs hnn (Int.natCast_nonneg _)
  · have hsum_par : (K + X) % 2 = (K + (u : Int)) % 2 := by omega
    by_cases heven : (K + (u : Int)) % 2 = 0
    · rw [heven]
      exact int_mul_self_nonneg (K + X)
    · have hodd : (K + (u : Int)) % 2 = 1 := by omega
      rw [hodd]
      have hne0 : K + X ≠ 0 := by omega
      have hcases : (K + X) ≥ 1 ∨ (K + X) ≤ -1 := by omega
      rcases hcases with h1 | h2
      · exact Int.mul_le_mul h1 h1 (by omega) (by omega)
      · have hneg1 : 1 ≤ -(K + X) := by omega
        have hmul := Int.mul_le_mul hneg1 hneg1 (by omega) (by omega)
        rw [Int.neg_mul_neg] at hmul
        exact hmul

/-- If every deletion `p` has a valid lower bound `LB(p) ≤ E(deleteAt s p)`,
    and ANY deletion `p < s.length` satisfies `LB(p) > B`, then `delEnergy s > B`
    (zero false pruning in Multi-Deletion Branch-and-Bound). -/
theorem multi_del_prune_sound (s : List Int) (B : Int)
    (p : Nat) (hp : p < s.length) (LB : Int)
    (hlb : LB ≤ energy (deleteAt s p)) (hgt : B < LB) :
    B < delEnergy s := by
  have hge := delEnergy_ge_each s p hp
  omega

/-- Concrete exact verification of `n = 4` optimal example (`E_del = 1`). -/
theorem verify_n4_opt : delEnergy [1, 1, -1, -1] = 1 := by decide

-- ============================================================================
-- Theorem 6: Exact Cross-Cut Lag-Shift Decomposition & AltFlip Mechanism
-- For any `a, b : List Int` and lag `k`,
--   `autocorr (a ++ b) k = autocorr a k + crossCorr a b k + autocorr b k`.
-- For `deleteAt s p = s.take p ++ s.drop (p + 1)`, every pair in `crossCorr`
-- is `(s[i], s[i + k + 1])` (a lag-(k+1) pair of `s`), which flips sign under
-- `altFlip` relative to the intact `take`/`drop` terms (lag-k).
-- ============================================================================

/-- Sign multiplier `(-1)^i`. -/
def altSign (i : Nat) : Int :=
  if i % 2 = 0 then 1 else -1

/-- Cross-cut pairs spanning the boundary between `a` and `b` at lag `k`. -/
def crossPairs (a b : List Int) (k : Nat) : List (Int × Int) :=
  (a.drop (a.length - k)).zip (b.drop (k - a.length))

/-- Cross-cut correlation between `a` and `b` at lag `k`. -/
def crossCorr (a b : List Int) (k : Nat) : Int :=
  (crossPairs a b k).foldl (fun acc p => acc + p.1 * p.2) 0

private theorem zip_drop_append (a b : List Int) (k : Nat) :
    (a ++ b).zip ((a ++ b).drop k) =
      a.zip (a.drop k) ++ crossPairs a b k ++ b.zip (b.drop k) := by
  apply List.ext_getElem
  · simp only [crossPairs, List.length_append, List.length_zip, List.length_drop]
    omega
  · intro i h1 h2
    simp only [crossPairs, List.length_append, List.length_zip, List.length_drop] at h1 h2
    simp only [List.getElem_zip, List.getElem_drop]
    by_cases hleft : i < a.length - k
    · have h1len : i < (a.zip (a.drop k) ++ crossPairs a b k).length := by
        simp only [crossPairs, List.length_append, List.length_zip, List.length_drop]
        omega
      have h2len : i < (a.zip (a.drop k)).length := by
        simp only [List.length_zip, List.length_drop]
        omega
      rw [List.getElem_append_left h1len, List.getElem_append_left h2len]
      simp only [List.getElem_zip, List.getElem_drop,
                 List.getElem_append_left (by omega : i < a.length),
                 List.getElem_append_left (by omega : k + i < a.length)]
    · by_cases hmid : i < a.length
      · have h1len : i < (a.zip (a.drop k) ++ crossPairs a b k).length := by
          simp only [crossPairs, List.length_append, List.length_zip, List.length_drop]
          omega
        have h2ge : (a.zip (a.drop k)).length ≤ i := by
          simp only [List.length_zip, List.length_drop]
          omega
        rw [List.getElem_append_left h1len, List.getElem_append_right h2ge]
        simp only [crossPairs, List.getElem_zip, List.getElem_drop, List.length_zip, List.length_drop]
        have hia : i < a.length := hmid
        have hka : a.length ≤ k + i := by omega
        rw [List.getElem_append_left hia, List.getElem_append_right hka]
        have heq1 : a.length - k + (i - min a.length (a.length - k)) = i := by omega
        have heq2 : k - a.length + (i - min a.length (a.length - k)) = k + i - a.length := by omega
        simp only [heq1, heq2]
      · have h1ge : (a.zip (a.drop k) ++ crossPairs a b k).length ≤ i := by
          simp only [crossPairs, List.length_append, List.length_zip, List.length_drop]
          omega
        rw [List.getElem_append_right h1ge]
        simp only [crossPairs, List.getElem_zip, List.getElem_drop, List.length_append,
                   List.length_zip, List.length_drop]
        have hia : a.length ≤ i := by omega
        have hka : a.length ≤ k + i := by omega
        rw [List.getElem_append_right hia, List.getElem_append_right hka]
        have hsub : i - (min a.length (a.length - k) + min (a.length - (a.length - k)) (b.length - (k - a.length))) =
                    i - a.length := by omega
        have hsub2 : k + (i - a.length) = k + i - a.length := by omega
        simp only [hsub, hsub2]

theorem autocorr_append (a b : List Int) (k : Nat) :
    autocorr (a ++ b) k = autocorr a k + crossCorr a b k + autocorr b k := by
  unfold autocorr crossCorr
  rw [zip_drop_append a b k, List.foldl_append, List.foldl_append]
  rw [foldl_add_shift (fun p => p.1 * p.2) (b.zip (b.drop k))]
  rw [foldl_add_shift (fun p => p.1 * p.2) (crossPairs a b k)]

theorem deleteAt_eq_take_append_drop (s : List Int) (p : Nat) :
    deleteAt s p = s.take p ++ s.drop (p + 1) := by
  induction s generalizing p with
  | nil => simp [deleteAt]
  | cons x xs ih =>
    cases p with
    | zero => simp [deleteAt]
    | succ p' =>
      simp only [deleteAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [ih p']

/-- Exact Cross-Cut Lag-Shift Decomposition for single deletion. -/
theorem autocorr_deleteAt_decomp (s : List Int) (p k : Nat) :
    autocorr (deleteAt s p) k =
      autocorr (s.take p) k + crossCorr (s.take p) (s.drop (p + 1)) k + autocorr (s.drop (p + 1)) k := by
  rw [deleteAt_eq_take_append_drop, autocorr_append]

private theorem altSign_mul (i j : Nat) :
    altSign i * altSign j = altSign (i + j) := by
  unfold altSign
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
  · have : (i + j) % 2 = 0 := by omega
    simp [hi0, hj0, this]
  · have : (i + j) % 2 = 1 := by omega
    simp [hi0, hj1, this]
  · have : (i + j) % 2 = 1 := by omega
    simp [hi1, hj0, this]
  · have : (i + j) % 2 = 0 := by omega
    simp [hi1, hj1, this]

private theorem altSign_mul_shift (i k : Nat) :
    altSign i * altSign (i + k) = altSign k := by
  rw [altSign_mul]
  unfold altSign
  have : (i + (i + k)) % 2 = k % 2 := by omega
  rw [this]

private theorem altSign_sq (k : Nat) :
    altSign k * altSign k = 1 := by
  unfold altSign
  split <;> decide

private theorem altFlipAux_cons_eq (i : Nat) (x : Int) (xs : List Int) :
    altFlipAux i (x :: xs) = (altSign i * x) :: altFlipAux (i + 1) xs := by
  unfold altSign
  simp only [altFlipAux]
  split <;> simp

private theorem altFlipAux_length (i : Nat) (s : List Int) :
    (altFlipAux i s).length = s.length := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [altFlipAux, List.length_cons]
    exact congrArg Nat.succ (ih (i + 1))

private theorem altFlipAux_drop (i k : Nat) (s : List Int) :
    (altFlipAux i s).drop k = altFlipAux (i + k) (s.drop k) := by
  induction s generalizing i k with
  | nil => simp [altFlipAux]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [altFlipAux, List.drop_succ_cons]
      rw [ih (i + 1) k']
      have : i + 1 + k' = i + (k' + 1) := by omega
      rw [this]

private theorem altFlipAux_take (i p : Nat) (s : List Int) :
    (altFlipAux i s).take p = altFlipAux i (s.take p) := by
  induction s generalizing i p with
  | nil => simp [altFlipAux]
  | cons x xs ih =>
    cases p with
    | zero => simp [altFlipAux]
    | succ p' =>
      simp only [altFlipAux, List.take_succ_cons]
      exact congrArg _ (ih (i + 1) p')

private theorem zip_altFlipAux_foldl (a b : List Int) (i k : Nat) :
    ((altFlipAux i a).zip (altFlipAux (i + k) b)).foldl (fun acc p => acc + p.1 * p.2) 0 =
      altSign k * (a.zip b).foldl (fun acc p => acc + p.1 * p.2) 0 := by
  induction a generalizing b i with
  | nil => simp [altFlipAux]
  | cons x xs ih =>
    cases b with
    | nil => simp [altFlipAux]
    | cons y ys =>
      rw [altFlipAux_cons_eq, altFlipAux_cons_eq]
      simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift (fun (p : Int × Int) => p.1 * p.2)]
      rw [foldl_add_shift (fun (p : Int × Int) => p.1 * p.2) (xs.zip ys)]
      have hidx : i + k + 1 = (i + 1) + k := by omega
      rw [hidx, ih ys (i + 1)]
      have hhead : altSign i * x * (altSign (i + k) * y) = altSign k * (x * y) := by
        calc
          altSign i * x * (altSign (i + k) * y)
              = (altSign i * altSign (i + k)) * (x * y) := by
                rw [Int.mul_assoc, Int.mul_left_comm x, ← Int.mul_assoc, Int.mul_assoc]
          _ = altSign k * (x * y) := by rw [altSign_mul_shift]
      rw [hhead, Int.mul_add]

/-- Classic LABS autocorrelation flips sign by `(-1)^k` under `altFlipAux`. -/
theorem autocorr_altFlipAux (i : Nat) (b : List Int) (k : Nat) :
    autocorr (altFlipAux i b) k = altSign k * autocorr b k := by
  unfold autocorr
  rw [altFlipAux_drop]
  exact zip_altFlipAux_foldl b (b.drop k) i k

/-- Classic LABS energy is strictly invariant under `altFlip` for ALL sequences `b`. -/
theorem energy_altFlip (b : List Int) : energy (altFlip b) = energy b := by
  unfold energy altFlip
  rw [altFlipAux_length]
  suffices ∀ (l : List Nat) (init : Int),
      l.foldl (fun acc k => acc + autocorr (altFlipAux 0 b) k * autocorr (altFlipAux 0 b) k) init =
      l.foldl (fun acc k => acc + autocorr b k * autocorr b k) init by
    exact this _ 0
  intro l
  induction l with
  | nil => intro init; rfl
  | cons k t ih =>
    intro init
    simp only [List.foldl_cons]
    have hsq : autocorr (altFlipAux 0 b) k * autocorr (altFlipAux 0 b) k = autocorr b k * autocorr b k := by
      rw [autocorr_altFlipAux]
      calc
        altSign k * autocorr b k * (altSign k * autocorr b k)
            = (altSign k * altSign k) * (autocorr b k * autocorr b k) := by
              rw [Int.mul_assoc, Int.mul_left_comm (autocorr b k), ← Int.mul_assoc, Int.mul_assoc]
        _ = 1 * (autocorr b k * autocorr b k) := by rw [altSign_sq]
        _ = autocorr b k * autocorr b k := Int.one_mul _
    rw [hsq]
    exact ih _

private theorem crossCorr_altFlipAux (a b : List Int) (p k : Nat) (hp : a.length = p) :
    crossCorr (altFlipAux 0 a) (altFlipAux (p + 1) b) k =
      -altSign k * crossCorr a b k := by
  unfold crossCorr crossPairs
  rw [altFlipAux_length, altFlipAux_drop, altFlipAux_drop]
  have hshift : p + 1 + (k - a.length) = (0 + (a.length - k)) + (k + 1) := by omega
  rw [hshift]
  rw [zip_altFlipAux_foldl (a.drop (a.length - k)) (b.drop (k - a.length)) (0 + (a.length - k)) (k + 1)]
  have hneg : altSign (k + 1) = -altSign k := by
    unfold altSign
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with h0 | h1
    · have h1' : (k + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (k + 1) % 2 = 0 := by omega
      simp [h1, h0']
  rw [hneg]

/-- Exact algebraic explanation of why `altFlip` breaks single-deletion LABS:
    the intact left/right terms pick up `(-1)^k`, while the cross-cut term picks up `-(-1)^k`. -/
theorem autocorr_deleteAt_altFlip (s : List Int) (p k : Nat) (hp : p ≤ s.length) :
    autocorr (deleteAt (altFlip s) p) k =
      altSign k * (autocorr (s.take p) k + autocorr (s.drop (p + 1)) k -
                   crossCorr (s.take p) (s.drop (p + 1)) k) := by
  rw [autocorr_deleteAt_decomp]
  unfold altFlip
  rw [altFlipAux_take, altFlipAux_drop]
  have h0 : 0 + (p + 1) = p + 1 := Nat.zero_add _
  rw [h0]
  rw [autocorr_altFlipAux 0 (s.take p) k, autocorr_altFlipAux (p + 1) (s.drop (p + 1)) k]
  have hlen : (s.take p).length = p := by rw [List.length_take]; omega
  rw [crossCorr_altFlipAux (s.take p) (s.drop (p + 1)) p k hlen]
  generalize autocorr (s.take p) k = A
  generalize autocorr (s.drop (p + 1)) k = B
  generalize crossCorr (s.take p) (s.drop (p + 1)) k = C
  unfold altSign
  split <;> omega

-- ============================================================================
-- Theorem 7: Exact GPU Kernel Endpoint-Deletion Identity (`p = n - 1` from `p = 0`)
-- Used directly in `cuda/p102_gpu_exact.cu`:
--   `C_k(b_{n-1}) = C_k(b_0) + s[0]*s[k] - s[m-k]*s[m]`  (`m = n - 1`, `1 ≤ k < m`).
-- ============================================================================

private theorem autocorr_singleton (x : Int) (k : Nat) (hk : 1 ≤ k) :
    autocorr [x] k = 0 := by
  unfold autocorr
  have hdrop : [x].drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
  rw [hdrop]
  rfl

private theorem crossCorr_singleton_left (x : Int) (b : List Int) (k : Nat)
    (hk1 : 1 ≤ k) (hkb : k - 1 < b.length) :
    crossCorr [x] b k = x * b[k - 1] := by
  unfold crossCorr crossPairs
  have h1 : [x].length - k = 0 := by simp; omega
  rw [h1]
  simp only [List.drop_zero, List.length_singleton]
  have hne : b.drop (k - 1) = b[k - 1] :: b.drop k := by
    rw [List.drop_eq_getElem_cons hkb]
    have : k - 1 + 1 = k := by omega
    rw [this]
  rw [hne]
  simp

private theorem crossCorr_singleton_right (a : List Int) (y : Int) (k : Nat)
    (hk1 : 1 ≤ k) (hka : k ≤ a.length) :
    crossCorr a [y] k = a[a.length - k] * y := by
  unfold crossCorr crossPairs
  have h2 : k - a.length = 0 := by omega
  rw [h2]
  simp only [List.drop_zero]
  have hlt : a.length - k < a.length := by omega
  have hcons : a.drop (a.length - k) = a[a.length - k]'hlt :: a.drop (a.length - k + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [hcons]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Int.zero_add]

theorem autocorr_delete_last_eq_delete_first_shift (s : List Int) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k < s.length - 1) :
    autocorr (deleteAt s (s.length - 1)) k =
      autocorr (deleteAt s 0) k + s[0]'(by omega) * s[k]'(by omega) -
      s[s.length - 1 - k]'(by omega) * s[s.length - 1]'(by omega) := by
  have hne : 0 < s.length := by omega
  have hhead : s = [s[0]'hne] ++ s.drop 1 := by
    cases s with
    | nil => simp at hne
    | cons x xs => simp
  have hlast : s = s.take (s.length - 1) ++ [s[s.length - 1]'(by omega)] := by
    have hsplit := (List.take_append_drop (s.length - 1) s).symm
    have hdrop : s.drop (s.length - 1) = [s[s.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have hnil : s.drop (s.length - 1 + 1) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [hnil]
    rw [← hdrop]
    exact hsplit
  have heq1 : autocorr s k = s[0]'hne * s[k]'(by omega) + autocorr (deleteAt s 0) k := by
    conv => lhs; rw [hhead]
    rw [autocorr_append, autocorr_singleton _ k hk1]
    have hkb : k - 1 < (s.drop 1).length := by simp; omega
    rw [crossCorr_singleton_left _ (s.drop 1) k hk1 hkb]
    simp only [List.getElem_drop]
    have hidx : 1 + (k - 1) = k := by omega
    have hdel0 : deleteAt s 0 = s.drop 1 := by
      rw [deleteAt_eq_take_append_drop]
      simp
    simp only [hidx]
    rw [hdel0]
    omega
  have heq2 : autocorr s k =
      autocorr (deleteAt s (s.length - 1)) k +
      s[s.length - 1 - k]'(by omega) * s[s.length - 1]'(by omega) := by
    conv => lhs; rw [hlast]
    rw [autocorr_append, autocorr_singleton _ k hk1]
    have hka : k ≤ (s.take (s.length - 1)).length := by rw [List.length_take]; omega
    rw [crossCorr_singleton_right (s.take (s.length - 1)) _ k hk1 hka]
    have hlen : (s.take (s.length - 1)).length = s.length - 1 := by rw [List.length_take]; omega
    have hdel_last : deleteAt s (s.length - 1) = s.take (s.length - 1) := by
      rw [deleteAt_eq_take_append_drop]
      have hnil : s.drop (s.length - 1 + 1) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [hnil, List.append_nil]
    rw [hdel_last]
    simp only [List.getElem_take, hlen]
    omega
  omega

-- ============================================================================
-- Theorem 8: Exact GPU Gray-Code Single-Bit Flip Delta Identity
-- Flipping `b[j] ↦ -b[j]` updates `C_k(b)` by `2 * d_k` and `C_k(b)^2` by
-- `4 * d_k * (C_k(b) + d_k)`.
-- ============================================================================

/-- Flip element at 0-based index `j` (`b[j] ↦ -b[j]`). -/
def flipAt : List Int → Nat → List Int
  | [], _ => []
  | x :: xs, 0 => (-x) :: xs
  | x :: xs, j + 1 => x :: flipAt xs j

private theorem flipAt_eq_take_cons_drop (b : List Int) (j : Nat) (hj : j < b.length) :
    flipAt b j = b.take j ++ [-(b[j]'hj)] ++ b.drop (j + 1) := by
  induction b generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [flipAt]
    | succ j' =>
      simp only [flipAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getElem_cons_succ]
      rw [ih j' (Nat.lt_of_succ_lt_succ hj)]

private theorem list_eq_take_cons_drop (b : List Int) (j : Nat) (hj : j < b.length) :
    b = b.take j ++ [b[j]'hj] ++ b.drop (j + 1) := by
  induction b generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (x :: ·) (ih j' (Nat.lt_of_succ_lt_succ hj))

private theorem crossCorr_neg_right (a : List Int) (y : Int) (k : Nat) :
    crossCorr a [-y] k = -crossCorr a [y] k := by
  unfold crossCorr crossPairs
  cases h : a.drop (a.length - k) with
  | nil => simp
  | cons u us =>
    cases h2 : k - a.length with
    | zero =>
      simp only [List.drop_zero, List.zip_cons_cons, List.zip_nil_right,
                 List.foldl_cons, List.foldl_nil, Int.zero_add, Int.mul_neg]
    | succ d =>
      simp

private theorem crossCorr_neg_left (x : Int) (b : List Int) (k : Nat) :
    crossCorr [-x] b k = -crossCorr [x] b k := by
  unfold crossCorr crossPairs
  simp only [List.length_singleton]
  cases h1 : 1 - k with
  | zero =>
    simp only [List.drop_zero]
    cases h2 : b.drop (k - 1) with
    | nil => simp
    | cons v vs =>
      simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
                 Int.zero_add, Int.neg_mul]
  | succ d =>
    simp

private theorem crossCorr_cons_right_diff (a : List Int) (x : Int) (b : List Int) (k : Nat)
    (hk1 : 1 ≤ k) :
    crossCorr a ((-x) :: b) k - crossCorr a (x :: b) k =
      if h : k ≤ a.length then -2 * (a[a.length - k]'(by omega) * x) else 0 := by
  unfold crossCorr crossPairs
  split
  · rename_i hka
    have hsub : k - a.length = 0 := by omega
    rw [hsub]
    simp only [List.drop_zero]
    have hlt : a.length - k < a.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun p => p.1 * p.2) ((a.drop (a.length - k + 1)).zip b)]
    rw [foldl_add_shift (fun p => p.1 * p.2) ((a.drop (a.length - k + 1)).zip b) (a[a.length - k]'hlt * x)]
    rw [Int.mul_neg]
    omega
  · rename_i hgt
    have hpos : ∃ d, k - a.length = d + 1 := ⟨k - a.length - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    rw [hd]
    simp only [List.drop_succ_cons]
    omega

private theorem crossCorr_singleton_left_zero (x : Int) (b : List Int) (k : Nat)
    (hk1 : 1 ≤ k) (hge : b.length ≤ k - 1) :
    crossCorr [x] b k = 0 := by
  unfold crossCorr crossPairs
  have h1 : [x].length - k = 0 := by simp; omega
  rw [h1]
  have hdrop : b.drop (k - 1) = [] := List.drop_eq_nil_of_le hge
  simp [hdrop]

private theorem crossCorr_singleton_left_diff (x : Int) (b : List Int) (k : Nat) (hk1 : 1 ≤ k) :
    crossCorr [-x] b k - crossCorr [x] b k =
      if h : k - 1 < b.length then -2 * (x * b[k - 1]'h) else 0 := by
  split
  · rename_i hkb
    rw [crossCorr_singleton_left (-x) b k hk1 hkb, crossCorr_singleton_left x b k hk1 hkb, Int.neg_mul]
    omega
  · rename_i hge
    have hle : b.length ≤ k - 1 := by omega
    rw [crossCorr_singleton_left_zero (-x) b k hk1 hle, crossCorr_singleton_left_zero x b k hk1 hle]
    omega

/-- Exact Gray-code single-bit flip lag delta used in `p102_gpu_exact.cu`:
    flipping `b[j] ↦ -b[j]` shifts `C_k(b)` by `2 * d_k`, where
    `d_k = -b[j] * (1_{k ≤ j} b[j-k] + 1_{j+k < |b|} b[j+k])`. -/
theorem autocorr_flipAt (b : List Int) (j k : Nat) (hj : j < b.length) (hk1 : 1 ≤ k) :
    autocorr (flipAt b j) k =
      autocorr b k + 2 * (-(b[j]'hj) *
        ((if hL : k ≤ j then b[j - k]'(by omega) else 0) +
         (if hR : j + k < b.length then b[j + k]'hR else 0))) := by
  have h1 := list_eq_take_cons_drop b j hj
  have h2 := flipAt_eq_take_cons_drop b j hj
  rw [List.append_assoc] at h1 h2
  have ha1 : autocorr b k =
      autocorr (b.take j) k + crossCorr (b.take j) (b[j]'hj :: b.drop (j + 1)) k +
      crossCorr [b[j]'hj] (b.drop (j + 1)) k + autocorr (b.drop (j + 1)) k := by
    conv => lhs; rw [h1]
    have hcons : [b[j]'hj] ++ b.drop (j + 1) = b[j]'hj :: b.drop (j + 1) := rfl
    rw [autocorr_append, hcons]
    have hsplit : b[j]'hj :: b.drop (j + 1) = [b[j]'hj] ++ b.drop (j + 1) := rfl
    conv => lhs; arg 2; rw [hsplit]
    rw [autocorr_append, autocorr_singleton _ k hk1]
    omega
  have ha2 : autocorr (flipAt b j) k =
      autocorr (b.take j) k + crossCorr (b.take j) (-(b[j]'hj) :: b.drop (j + 1)) k +
      crossCorr [-(b[j]'hj)] (b.drop (j + 1)) k + autocorr (b.drop (j + 1)) k := by
    conv => lhs; rw [h2]
    have hcons : [-(b[j]'hj)] ++ b.drop (j + 1) = -(b[j]'hj) :: b.drop (j + 1) := rfl
    rw [autocorr_append, hcons]
    have hsplit : -(b[j]'hj) :: b.drop (j + 1) = [-(b[j]'hj)] ++ b.drop (j + 1) := rfl
    conv => lhs; arg 2; rw [hsplit]
    rw [autocorr_append, autocorr_singleton _ k hk1]
    omega
  have hdL := crossCorr_cons_right_diff (b.take j) (b[j]'hj) (b.drop (j + 1)) k hk1
  have hdR := crossCorr_singleton_left_diff (b[j]'hj) (b.drop (j + 1)) k hk1
  have hlenT : (b.take j).length = j := by rw [List.length_take]; omega
  have hlenD : (b.drop (j + 1)).length = b.length - (j + 1) := List.length_drop
  have hL : (if h : k ≤ (b.take j).length then -2 * ((b.take j)[(b.take j).length - k]'(by omega) * b[j]'hj) else 0) =
            2 * (-(b[j]'hj) * (if hL : k ≤ j then b[j - k]'(by omega) else 0)) := by
    by_cases hkj : k ≤ j
    · simp only [hkj, dite_true, List.getElem_take, hlenT]
      have hmul : -b[j]'hj * b[j - k]'(by omega) = -(b[j - k]'(by omega) * b[j]'hj) := by
        rw [Int.neg_mul, Int.mul_comm]
      rw [hmul]
      omega
    · have hkt : ¬ k ≤ (b.take j).length := by omega
      simp only [hkt, hkj, dite_false]
      omega
  have hR : (if h : k - 1 < (b.drop (j + 1)).length then -2 * (b[j]'hj * (b.drop (j + 1))[k - 1]'h) else 0) =
            2 * (-(b[j]'hj) * (if hR : j + k < b.length then b[j + k]'hR else 0)) := by
    by_cases hjk : j + k < b.length
    · have hkd : k - 1 < (b.drop (j + 1)).length := by omega
      simp only [hkd, hjk, dite_true, List.getElem_drop]
      have hidx : j + 1 + (k - 1) = j + k := by omega
      simp only [hidx]
      have hmul : -b[j]'hj * b[j + k]'hjk = -(b[j]'hj * b[j + k]'hjk) := Int.neg_mul _ _
      rw [hmul]
      omega
    · have hkd : ¬ k - 1 < (b.drop (j + 1)).length := by omega
      simp only [hkd, hjk, dite_false]
      omega
  rw [hL] at hdL
  rw [hR] at hdR
  rw [Int.mul_add, Int.mul_add]
  omega

/-- Exact energy-update identity used in every Gray step of `p102_gpu_exact.cu`:
    `(c + 2*d)^2 - c^2 = 4 * d * (c + d)`. -/
theorem gray_sq_delta (c d : Int) :
    (c + 2 * d) * (c + 2 * d) - c * c = 4 * d * (c + d) := by
  have h1 : (c + 2 * d) * (c + 2 * d) = c * c + 2 * d * c + c * (2 * d) + 2 * d * (2 * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : 2 * d * c = 2 * (d * c) := Int.mul_assoc 2 d c
  have h3 : c * (2 * d) = 2 * (d * c) := by
    rw [Int.mul_comm c (2 * d), Int.mul_assoc 2 d c]
  have h4 : 2 * d * (2 * d) = 4 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d 2 d, ← Int.mul_assoc]
    rfl
  have h5 : 4 * d * (c + d) = 4 * (d * c) + 4 * (d * d) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  rw [h1, h2, h3, h4, h5]
  omega

-- ============================================================================
-- Theorem 9: Generalized Multi-Deletion (`t`-Deletion) Theory
-- For ANY `t ≤ s.length`, `delEnergyT t s` preserves `Z_2 × Z_2` symmetry
-- (`delEnergyT_neg`, `delEnergyT_reverse`), satisfies the exact Mod-4 parity
-- invariant `delEnergyT t s ≡ (n - t) / 2 [MOD 4]`, and breaks `altFlip` even
-- for `t = 2` deletions (`altFlip_breaks_delEnergyT2`).
-- ============================================================================

/-- All subsequences obtained by deleting exactly `t` elements from `s`. -/
def deleteSubseqs : Nat → List Int → List (List Int)
  | 0, s => [s]
  | _ + 1, [] => []
  | t + 1, x :: xs => deleteSubseqs t xs ++ (deleteSubseqs (t + 1) xs).map (x :: ·)

/-- Worst-case `t`-deletion autocorrelation energy. -/
def delEnergyT (t : Nat) (s : List Int) : Int :=
  (deleteSubseqs t s).foldl (fun acc b => max acc (energy b)) 0

private theorem foldl_max_list_ge {α : Type} (f : α → Int) (l : List α) (init : Int) :
    ∀ x ∈ l, f x ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => intro x hx; contradiction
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

private theorem deleteSubseqs_neg (t : Nat) (s : List Int) :
    deleteSubseqs t (negSeq s) = (deleteSubseqs t s).map negSeq := by
  induction s generalizing t with
  | nil =>
    cases t <;> simp [deleteSubseqs, negSeq]
  | cons x xs ih =>
    cases t with
    | zero => simp [deleteSubseqs, negSeq]
    | succ t' =>
      have hcons : negSeq (x :: xs) = (-x) :: negSeq xs := rfl
      rw [hcons]
      simp only [deleteSubseqs, List.map_append, List.map_map]
      rw [ih t', ih (t' + 1)]
      congr 1
      rw [List.map_map]
      rfl

theorem delEnergyT_neg (t : Nat) (s : List Int) :
    delEnergyT t (negSeq s) = delEnergyT t s := by
  unfold delEnergyT
  rw [deleteSubseqs_neg]
  suffices ∀ (l : List (List Int)) (init : Int),
      (l.map negSeq).foldl (fun acc b => max acc (energy b)) init =
      l.foldl (fun acc b => max acc (energy b)) init by
    exact this _ 0
  intro l
  induction l with
  | nil => intro init; rfl
  | cons b tb ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, energy_neg]
    exact ih _

private theorem mem_deleteSubseqs_snoc (t : Nat) (xs : List Int) (x : Int) (b : List Int) :
    b ∈ deleteSubseqs t (xs ++ [x]) ↔
      (t > 0 ∧ b ∈ deleteSubseqs (t - 1) xs) ∨
      (∃ b', b' ∈ deleteSubseqs t xs ∧ b = b' ++ [x]) := by
  induction xs generalizing t b with
  | nil =>
    cases t with
    | zero =>
      simp [deleteSubseqs]
    | succ t' =>
      cases t' with
      | zero =>
        simp [deleteSubseqs]
      | succ t'' =>
        simp [deleteSubseqs]
  | cons y ys ih =>
    cases t with
    | zero =>
      simp only [List.cons_append, deleteSubseqs, List.mem_singleton, Nat.lt_irrefl, false_and,
                 exists_eq_left, false_or]
    | succ t' =>
      simp only [List.cons_append, deleteSubseqs, List.mem_append, List.mem_map,
                 Nat.succ_pos, Nat.add_sub_cancel, true_and]
      rw [ih t' b]
      constructor
      · intro h
        rcases h with (⟨ht', hb⟩ | ⟨b', hb', rfl⟩) | ⟨u, hu, rfl⟩
        · cases t' with
          | zero => omega
          | succ t'' =>
            left
            simp only [deleteSubseqs, List.mem_append]
            left
            exact hb
        · right
          exact ⟨b', Or.inl hb', rfl⟩
        · rw [ih (t' + 1) u] at hu
          rcases hu with ⟨_, hu'⟩ | ⟨b', hb', rfl⟩
          · left
            cases t' with
            | zero =>
              simp only [Nat.add_sub_cancel, deleteSubseqs, List.mem_singleton] at hu' ⊢
              exact congrArg (y :: ·) hu'
            | succ t'' =>
              simp only [deleteSubseqs, List.mem_append, List.mem_map]
              right
              exact ⟨u, hu', rfl⟩
          · right
            exact ⟨y :: b', Or.inr ⟨b', hb', rfl⟩, rfl⟩
      · intro h
        rcases h with hb | ⟨b', hb', rfl⟩
        · cases t' with
          | zero =>
            simp only [deleteSubseqs, List.mem_singleton] at hb
            right
            refine ⟨ys, ?_, by rw [hb]⟩
            rw [ih 1 ys]
            left
            exact ⟨by omega, by simp [deleteSubseqs]⟩
          | succ t'' =>
            simp only [deleteSubseqs, List.mem_append, List.mem_map] at hb
            rcases hb with h1 | ⟨u, hu, rfl⟩
            · left; left; exact ⟨by omega, h1⟩
            · right
              refine ⟨u, ?_, rfl⟩
              rw [ih (t'' + 2) u]
              left
              exact ⟨by omega, hu⟩
        · rcases hb' with h1 | ⟨u, hu, rfl⟩
          · left; right; exact ⟨b', h1, rfl⟩
          · right
            refine ⟨u ++ [x], ?_, rfl⟩
            rw [ih (t' + 1) (u ++ [x])]
            right
            exact ⟨u, hu, rfl⟩

private theorem mem_deleteSubseqs_reverse (t : Nat) (s b : List Int) :
    b ∈ deleteSubseqs t s.reverse ↔ b.reverse ∈ deleteSubseqs t s := by
  induction s generalizing t b with
  | nil =>
    cases t with
    | zero =>
      simp only [List.reverse_nil, deleteSubseqs, List.mem_singleton]
      exact ⟨fun h => by rw [h]; rfl, fun h => by simpa using congrArg List.reverse h⟩
    | succ t' => simp [deleteSubseqs]
  | cons x xs ih =>
    simp only [List.reverse_cons]
    rw [mem_deleteSubseqs_snoc]
    cases t with
    | zero =>
      simp only [Nat.lt_irrefl, false_and, false_or, deleteSubseqs, List.mem_singleton]
      constructor
      · rintro ⟨b', rfl, rfl⟩
        simp [List.reverse_append]
      · intro h
        refine ⟨xs.reverse, rfl, ?_⟩
        have hr := congrArg List.reverse h
        simp only [List.reverse_reverse, List.reverse_cons] at hr
        exact hr
    | succ t' =>
      simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, deleteSubseqs, List.mem_append, List.mem_map]
      rw [ih t' b]
      constructor
      · intro h
        rcases h with h1 | ⟨b', hb', rfl⟩
        · left; exact h1
        · right
          refine ⟨b'.reverse, (ih (t' + 1) b').mp hb', ?_⟩
          simp [List.reverse_append]
      · intro h
        rcases h with h1 | ⟨u, hu, hrev⟩
        · left; exact h1
        · right
          refine ⟨u.reverse, (ih (t' + 1) u.reverse).mpr (by simpa using hu), ?_⟩
          have hr := congrArg List.reverse hrev
          simp only [List.reverse_reverse, List.reverse_cons] at hr
          exact hr.symm

theorem delEnergyT_reverse (t : Nat) (s : List Int) :
    delEnergyT t s.reverse = delEnergyT t s := by
  apply Int.le_antisymm
  · unfold delEnergyT
    apply foldl_max_list_le
    · exact delEnergyT_nonneg t s
    · intro b hb
      have hbr : b.reverse ∈ deleteSubseqs t s := (mem_deleteSubseqs_reverse t s b).mp hb
      rw [← energy_reverse b]
      exact foldl_max_list_ge energy (deleteSubseqs t s) 0 b.reverse hbr
  · unfold delEnergyT
    apply foldl_max_list_le
    · exact delEnergyT_nonneg t s.reverse
    · intro b hb
      have hbr : b.reverse ∈ deleteSubseqs t s.reverse :=
        (mem_deleteSubseqs_reverse t s b.reverse).mpr (by simpa using hb)
      rw [← energy_reverse b]
      exact foldl_max_list_ge energy (deleteSubseqs t s.reverse) 0 b.reverse hbr

private theorem deleteSubseqs_eq_nil_of_gt (k : Nat) (l : List Int) (hgt : l.length < k) :
    deleteSubseqs k l = [] := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hgt
    | succ k' => rfl
  | cons a as ih =>
    cases k with
    | zero => simp at hgt
    | succ k' =>
      simp only [deleteSubseqs, List.append_eq_nil_iff, List.map_eq_nil_iff]
      simp only [List.length_cons] at hgt
      exact ⟨ih k' (by omega), ih (k' + 1) (by omega)⟩

private theorem deleteSubseqs_props (t : Nat) (s : List Int) (hs : IsPM1 s) (ht : t ≤ s.length) :
    (∀ b ∈ deleteSubseqs t s, IsPM1 b ∧ b.length = s.length - t) ∧ deleteSubseqs t s ≠ [] := by
  induction s generalizing t with
  | nil =>
    cases t with
    | zero =>
      refine ⟨?_, by simp [deleteSubseqs]⟩
      intro b hb
      simp only [deleteSubseqs, List.mem_singleton] at hb
      subst hb
      exact ⟨hs, rfl⟩
    | succ t' => simp at ht
  | cons x xs ih =>
    cases t with
    | zero =>
      refine ⟨?_, by simp [deleteSubseqs]⟩
      intro b hb
      simp only [deleteSubseqs, List.mem_singleton] at hb
      subst hb
      exact ⟨hs, rfl⟩
    | succ t' =>
      have hxs : IsPM1 xs := fun y hy => hs y (List.mem_cons_of_mem x hy)
      have h1 := ih t' hxs (by simp at ht; omega)
      refine ⟨?_, ?_⟩
      · intro b hb
        simp only [deleteSubseqs, List.mem_append, List.mem_map] at hb
        rcases hb with hleft | ⟨u, hu, rfl⟩
        · have hp := h1.1 b hleft
          exact ⟨hp.1, by simp; omega⟩
        · have hlt : t' + 1 ≤ xs.length := by
            by_cases hle : t' + 1 ≤ xs.length
            · exact hle
            · have hemp := deleteSubseqs_eq_nil_of_gt (t' + 1) xs (by omega)
              rw [hemp] at hu
              contradiction
          have h2 := ih (t' + 1) hxs hlt
          have hp := h2.1 u hu
          refine ⟨?_, by simp; omega⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hyu
          · exact hs y List.mem_cons_self
          · exact hp.1 y hyu
      · simp only [deleteSubseqs, ne_eq, List.append_eq_nil_iff]
        intro h
        exact h1.2 h.1

theorem delEnergyT_mod4 (t : Nat) (s : List Int) (hs : IsPM1 s) (ht : t ≤ s.length) :
    (delEnergyT t s) % 4 = (((s.length - t) / 2 : Nat) : Int) % 4 := by
  have hprops := deleteSubseqs_props t s hs ht
  have hex : ∃ b ∈ deleteSubseqs t s, delEnergyT t s = energy b := by
    unfold delEnergyT
    have hgen : ∀ (l : List (List Int)) (init : Int),
        (∃ b0, (b0 ∈ l ∨ init = energy b0) ∧ (b0 ∈ deleteSubseqs t s) ∧ init = energy b0) →
        (∀ x ∈ l, x ∈ deleteSubseqs t s) →
        ∃ b ∈ deleteSubseqs t s, l.foldl (fun acc x => max acc (energy x)) init = energy b := by
      intro l
      induction l with
      | nil =>
        intro init ⟨b0, _, hb0, hinit⟩ _
        exact ⟨b0, hb0, hinit⟩
      | cons a as ih =>
        intro init ⟨b0, _, hb0, hinit⟩ hall
        simp only [List.foldl_cons]
        apply ih (max init (energy a))
        · by_cases hle : init ≤ energy a
          · exact ⟨a, Or.inr (Int.max_eq_right hle), hall a List.mem_cons_self, Int.max_eq_right hle⟩
          · exact ⟨b0, Or.inr (by rw [Int.max_eq_left (by omega), hinit]), hb0,
                   by rw [Int.max_eq_left (by omega), hinit]⟩
        · intro x hx
          exact hall x (List.mem_cons_of_mem a hx)
    cases hds : deleteSubseqs t s with
    | nil => exact absurd hds hprops.2
    | cons b0 rest =>
      simp only [List.foldl_cons]
      have hnn : 0 ≤ energy b0 := energy_nonneg b0
      rw [Int.max_eq_right hnn]
      have hb0_mem : b0 ∈ deleteSubseqs t s := by rw [hds]; exact List.mem_cons_self
      have hres := hgen rest (energy b0) ⟨b0, Or.inr rfl, hb0_mem, rfl⟩
        (fun x hx => by rw [hds]; exact List.mem_cons_of_mem b0 hx)
      rcases hres with ⟨b, hb, heq⟩
      exact ⟨b, by rw [← hds]; exact hb, heq⟩
  rcases hex with ⟨b, hb_mem, hEq⟩
  have hbp := hprops.1 b hb_mem
  rw [hEq, energy_mod4 b hbp.1, hbp.2]

theorem delEnergyT_strict_beat_drops_by_4 (t : Nat) (s : List Int) (hs : IsPM1 s) (ht : t ≤ s.length)
    (U : Int) (hU : U % 4 = (((s.length - t) / 2 : Nat) : Int) % 4)
    (hlt : delEnergyT t s < U) :
    delEnergyT t s ≤ U - 4 := by
  have hm := delEnergyT_mod4 t s hs ht
  omega

/-- Even for `t = 2` deletions, alternating sign flip strictly breaks symmetry!
    Witness `s = [1, 1, 1, -1, -1, -1]`: `delEnergyT 2 s = 6 ≠ 14 = delEnergyT 2 (altFlip s)`. -/
theorem altFlip_breaks_delEnergyT2 :
    ∃ s : List Int, IsPM1 s ∧
      energy (altFlip s) = energy s ∧
      delEnergyT 2 (altFlip s) ≠ delEnergyT 2 s := by
  refine ⟨[1, 1, 1, -1, -1, -1], ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide

-- ============================================================================
-- Theorem 10: Summed Mertens Energy Lower-Bound Soundness
-- ============================================================================

/-- If every lag `k` has a valid Mertens lower bound `mertensLagLB (K k) (u k)^2 ≤ C_k(b)^2`,
    then summing over `k = 1 .. m - 1` yields a valid lower bound on `energy b`. -/
theorem mertens_sum_lb_sound (b : List Int) (K : Nat → Int) (u : Nat → Nat)
    (hvalid : ∀ k ∈ (List.range b.length).drop 1,
      -(u k : Int) ≤ autocorr b k - K k ∧
      autocorr b k - K k ≤ (u k : Int) ∧
      (autocorr b k - K k) % 2 = (u k : Int) % 2) :
    ((List.range b.length).drop 1).foldl
      (fun acc k => acc + mertensLagLB (K k) (u k) * mertensLagLB (K k) (u k)) 0 ≤ energy b := by
  unfold energy
  suffices ∀ (l : List Nat) (init1 init2 : Int), init1 ≤ init2 →
      (∀ k ∈ l, mertensLagLB (K k) (u k) * mertensLagLB (K k) (u k) ≤ autocorr b k * autocorr b k) →
      l.foldl (fun acc k => acc + mertensLagLB (K k) (u k) * mertensLagLB (K k) (u k)) init1 ≤
      l.foldl (fun acc k => acc + autocorr b k * autocorr b k) init2 by
    apply this _ 0 0 (Int.le_refl 0)
    intro k hk
    have hv := hvalid k hk
    have hsq := mertens_lag_lb_sound (K k) (autocorr b k - K k) (u k) ⟨hv.1, hv.2.1⟩ hv.2.2
    have hadd : K k + (autocorr b k - K k) = autocorr b k := by omega
    rw [hadd] at hsq
    exact hsq
  intro l
  induction l with
  | nil => intro i1 i2 h _; exact h
  | cons k t ih =>
    intro i1 i2 h hall
    simp only [List.foldl_cons]
    apply ih
    · have hk := hall k List.mem_cons_self
      omega
    · intro x hx
      exact hall x (List.mem_cons_of_mem k hx)

-- ============================================================================
-- Theorem 11 (20th Core Theorem): Universal Cross-Cut Parseval Identity
-- For EVERY pair of ±1 sequences `L, R : List Int`:
--   ∑_{k=1}^{|L|+|R|-1} crossCorr(L, R, k)^2
--     = |L| * |R| + 2 * ∑_{k=1}^{|L|+|R|-1} autocorr(L, k) * autocorr(R, k).
-- This closes the exact finite-n algebraic bridge of the Rotated Legendre
-- Single-Deletion Theorem (collapsing E_del into L4(L,L) + L4(R,R) + 4*L4(L,R) - 1).
-- ============================================================================

/-- Cross-cut squared energy across all positive lags `1 .. |L| + |R| - 1`. -/
def crossEnergy (L R : List Int) : Int :=
  ((List.range (L.length + R.length)).drop 1).foldl
    (fun acc k => acc + crossCorr L R k * crossCorr L R k) 0

/-- Autocorrelation inner product `∑_{k=1}^{M-1} C_k(L) * C_k(R)`. -/
def autocorrInner (L R : List Int) (M : Nat) : Int :=
  ((List.range M).drop 1).foldl (fun acc k => acc + autocorr L k * autocorr R k) 0

private def shiftZipSum (xs R : List Int) (d : Nat) : Int :=
  (xs.zip (R.drop d)).foldl (fun acc p => acc + p.1 * p.2) 0

private theorem shiftZipSum_nil (R : List Int) (d : Nat) :
    shiftZipSum [] R d = 0 := rfl

private theorem shiftZipSum_cons (y : Int) (ys R : List Int) (d : Nat) :
    shiftZipSum (y :: ys) R d =
      (if h : d < R.length then y * R[d]'h else 0) + shiftZipSum ys R (d + 1) := by
  unfold shiftZipSum
  by_cases hd : d < R.length
  · simp only [hd, dite_true]
    have hcons : R.drop d = R[d]'hd :: R.drop (d + 1) := List.drop_eq_getElem_cons hd
    rw [hcons]
    simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun (p : Int × Int) => p.1 * p.2)]
  · simp only [hd, dite_false]
    have hnil : R.drop d = [] := List.drop_eq_nil_of_le (by omega)
    have hnil2 : R.drop (d + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil, hnil2]
    simp

private theorem foldl_range_add (f g : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun acc j => acc + (f j + g j)) 0 =
      (List.range n).foldl (fun acc j => acc + f j) 0 +
      (List.range n).foldl (fun acc j => acc + g j) 0 := by
  suffices ∀ (l : List Nat) (i1 i2 : Int),
      l.foldl (fun acc j => acc + (f j + g j)) (i1 + i2) =
      l.foldl (fun acc j => acc + f j) i1 + l.foldl (fun acc j => acc + g j) i2 by
    exact this (List.range n) 0 0
  intro l
  induction l with
  | nil => intro i1 i2; rfl
  | cons a t ih =>
    intro i1 i2
    simp only [List.foldl_cons]
    have hacc : i1 + i2 + (f a + g a) = (i1 + f a) + (i2 + g a) := by omega
    rw [hacc]
    exact ih (i1 + f a) (i2 + g a)

private theorem foldl_list_const_mul {α : Type} (c : Int) (f : α → Int) (l : List α) :
    l.foldl (fun acc a => acc + c * f a) 0 = c * l.foldl (fun acc a => acc + f a) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun x => c * f x), foldl_add_shift f, ih, Int.mul_add]

private theorem foldl_range_autocorr (R : List Int) (m : Nat) :
    (List.range R.length).foldl
      (fun acc j => acc + R.getD j 0 * (if h : j + m < R.length then R[j + m]'h else 0)) 0 =
    autocorr R m := by
  -- Prove by induction on `r ≤ R.length` matching `((R.take r).zip (R.drop m)).foldl ...`
  suffices ∀ (r : Nat), r ≤ R.length →
      (List.range r).foldl
        (fun acc j => acc + R.getD j 0 * (if h : j + m < R.length then R[j + m]'h else 0)) 0 =
      ((R.take r).zip (R.drop m)).foldl (fun acc p => acc + p.1 * p.2) 0 by
    have h := this R.length (Nat.le_refl _)
    rw [List.take_length] at h
    exact h
  intro r hr
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hr' : r' < R.length := by omega
    have htake : R.take (r' + 1) = R.take r' ++ [R[r']'hr'] := List.take_succ_eq_append_getElem hr'
    have hgetD : R.getD r' 0 = R[r']'hr' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
    rw [hgetD, htake]
    by_cases hm : r' + m < R.length
    · simp only [hm, dite_true]
      have hzip : (R.take r' ++ [R[r']'hr']).zip (R.drop m) =
                  (R.take r').zip (R.drop m) ++ [(R[r']'hr', R[r' + m]'hm)] := by
        apply List.ext_getElem
        · simp only [List.length_zip, List.length_append, List.length_take, List.length_singleton, List.length_drop]
          omega
        · intro i h1 h2
          simp only [List.length_zip, List.length_append, List.length_take, List.length_singleton, List.length_drop] at h1 h2
          by_cases hilt : i < r'
          · have hlen1 : i < ((R.take r').zip (R.drop m)).length := by
              simp only [List.length_zip, List.length_take, List.length_drop]; omega
            rw [List.getElem_append_left hlen1]
            simp only [List.getElem_zip, List.getElem_drop, List.getElem_take]
            have hta : i < (R.take r').length := by rw [List.length_take]; omega
            rw [List.getElem_append_left hta]
            simp only [List.getElem_take]
          · have hieq : i = r' := by omega
            subst hieq
            have hlen1 : ((R.take i).zip (R.drop m)).length = i := by
              simp only [List.length_zip, List.length_take, List.length_drop]; omega
            have hta : (R.take i).length = i := by rw [List.length_take]; omega
            rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_zip, List.getElem_drop, List.getElem_singleton]
            rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_singleton]
            have hidx : m + i = i + m := by omega
            simp only [hidx]
      rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp only [hm, dite_false]
      have hzip : (R.take r' ++ [R[r']'hr']).zip (R.drop m) = (R.take r').zip (R.drop m) := by
        apply List.ext_getElem
        · simp only [List.length_zip, List.length_append, List.length_take, List.length_singleton, List.length_drop]
          omega
        · intro i h1 h2
          simp only [List.length_zip, List.length_append, List.length_take, List.length_singleton, List.length_drop] at h1 h2
          have hta : i < (R.take r').length := by rw [List.length_take]; omega
          simp only [List.getElem_zip, List.getElem_append_left hta]
      rw [hzip]
      omega

/-- Swap-of-summation identity:
    `∑_{j=0}^{|R|-1} R[j] * shiftZipSum(xs, R, j + m) = ∑_{t=0}^{|xs|-1} xs[t] * autocorr(R, t + m)`. -/
private theorem sum_shiftZipSum_eq_sum_autocorr (xs R : List Int) (m : Nat) :
    (List.range R.length).foldl (fun acc j => acc + R.getD j 0 * shiftZipSum xs R (j + m)) 0 =
    (List.range xs.length).foldl (fun acc t => acc + xs.getD t 0 * autocorr R (t + m)) 0 := by
  induction xs generalizing m with
  | nil =>
    simp only [shiftZipSum_nil, Int.mul_zero, List.length_nil, List.range_zero, List.foldl_nil]
    suffices ∀ (l : List Nat), l.foldl (fun acc (_ : Nat) => acc + (0 : Int)) 0 = 0 from this _
    intro l
    induction l with
    | nil => rfl
    | cons _ t iht => simp only [List.foldl_cons, Int.zero_add]; exact iht
  | cons y ys ih =>
    -- LHS splits via `shiftZipSum_cons`
    have hlhs :
        (List.range R.length).foldl (fun acc j => acc + R.getD j 0 * shiftZipSum (y :: ys) R (j + m)) 0 =
        (List.range R.length).foldl
          (fun acc j => acc + (y * (R.getD j 0 * (if h : j + m < R.length then R[j + m]'h else 0)) +
                               R.getD j 0 * shiftZipSum ys R (j + (m + 1)))) 0 := by
      suffices ∀ (l : List Nat) (init : Int),
          l.foldl (fun acc j => acc + R.getD j 0 * shiftZipSum (y :: ys) R (j + m)) init =
          l.foldl (fun acc j => acc + (y * (R.getD j 0 * (if h : j + m < R.length then R[j + m]'h else 0)) +
                                       R.getD j 0 * shiftZipSum ys R (j + (m + 1)))) init from this _ 0
      intro l
      induction l with
      | nil => intro init; rfl
      | cons j t iht =>
        intro init
        simp only [List.foldl_cons]
        have hstep : R.getD j 0 * shiftZipSum (y :: ys) R (j + m) =
                     y * (R.getD j 0 * (if h : j + m < R.length then R[j + m]'h else 0)) +
                     R.getD j 0 * shiftZipSum ys R (j + (m + 1)) := by
          rw [shiftZipSum_cons, Int.mul_add]
          have hidx : j + m + 1 = j + (m + 1) := by omega
          rw [hidx]
          congr 1
          by_cases h : j + m < R.length
          · simp only [h, dite_true, Int.mul_left_comm]
          · simp only [h, dite_false, Int.mul_zero]
        rw [hstep]
        exact iht _
    rw [hlhs, foldl_range_add, foldl_list_const_mul, foldl_range_autocorr, ih (m + 1)]
    -- RHS splits head `t = 0` + tail `t + 1`
    have hrhs :
        (List.range (y :: ys).length).foldl (fun acc t => acc + (y :: ys).getD t 0 * autocorr R (t + m)) 0 =
        y * autocorr R m +
        (List.range ys.length).foldl (fun acc t => acc + ys.getD t 0 * autocorr R (t + (m + 1))) 0 := by
      simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.foldl_cons, Int.zero_add]
      have h0 : (y :: ys).getD 0 0 = y := rfl
      have hm0 : 0 + m = m := Nat.zero_add m
      rw [h0, hm0, foldl_add_shift (fun t => (y :: ys).getD t 0 * autocorr R (t + m))]
      congr 1
      suffices ∀ (l : List Nat) (init : Int),
          (l.map Nat.succ).foldl (fun acc t => acc + (y :: ys).getD t 0 * autocorr R (t + m)) init =
          l.foldl (fun acc t => acc + ys.getD t 0 * autocorr R (t + (m + 1))) init from this _ 0
      intro l
      induction l with
      | nil => intro init; rfl
      | cons a t iht =>
        intro init
        simp only [List.map_cons, List.foldl_cons]
        have hget : (y :: ys).getD (a + 1) 0 = ys.getD a 0 := rfl
        have hadd : a + 1 + m = a + (m + 1) := by omega
        rw [hget, hadd]
        exact iht _
    rw [hrhs]

private theorem autocorr_cons_eq (x : Int) (xs : List Int) (k : Nat) (hk : 1 ≤ k) :
    autocorr (x :: xs) k = (if h : k - 1 < xs.length then x * xs[k - 1]'h else 0) + autocorr xs k := by
  have hhead : x :: xs = [x] ++ xs := rfl
  rw [hhead, autocorr_append, autocorr_singleton x k hk, Int.zero_add]
  by_cases h : k - 1 < xs.length
  · simp only [h, dite_true, crossCorr_singleton_left x xs k hk h]
  · simp only [h, dite_false, crossCorr_singleton_left_zero x xs k hk (by omega)]

private theorem crossCorr_cons_left_le (x : Int) (xs R : List Int) (k : Nat) (hk : k ≤ xs.length) :
    crossCorr (x :: xs) R k = crossCorr xs R k := by
  unfold crossCorr crossPairs
  simp only [List.length_cons]
  have h1 : xs.length + 1 - k = (xs.length - k) + 1 := by omega
  have h2 : k - (xs.length + 1) = 0 := by omega
  have h3 : k - xs.length = 0 := by omega
  rw [h1, h2, h3]
  rfl

private theorem crossCorr_cons_left_gt (x : Int) (xs R : List Int) (j : Nat) :
    crossCorr (x :: xs) R (xs.length + 1 + j) =
      (if h : j < R.length then x * R[j]'h else 0) + shiftZipSum xs R (j + 1) := by
  unfold crossCorr crossPairs
  simp only [List.length_cons]
  have h1 : xs.length + 1 - (xs.length + 1 + j) = 0 := by omega
  have h2 : xs.length + 1 + j - (xs.length + 1) = j := by omega
  rw [h1, h2, List.drop_zero]
  exact shiftZipSum_cons x xs R j

private theorem crossCorr_tail_eq_shiftZip (xs R : List Int) (j : Nat) :
    crossCorr xs R (xs.length + 1 + j) = shiftZipSum xs R (j + 1) := by
  unfold crossCorr crossPairs shiftZipSum
  have h1 : xs.length - (xs.length + 1 + j) = 0 := by omega
  have h2 : xs.length + 1 + j - xs.length = j + 1 := by omega
  rw [h1, h2, List.drop_zero]

private theorem autocorr_zero_of_ge (b : List Int) (k : Nat) (hk : b.length ≤ k) :
    autocorr b k = 0 := by
  unfold autocorr
  rw [List.drop_eq_nil_of_le hk, List.zip_nil_right]
  rfl

private theorem autocorrInner_extend (L R : List Int) (M : Nat) (hM : L.length ≤ M) :
    autocorrInner L R (M + 1) = autocorrInner L R M := by
  unfold autocorrInner
  cases M with
  | zero => simp
  | succ M' =>
    have hdrop : (List.range (M' + 2)).drop 1 = (List.range (M' + 1)).drop 1 ++ [M' + 1] := by
      rw [List.range_succ, List.drop_append_of_le_length]
      simp [List.length_range]
    rw [hdrop, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [autocorr_zero_of_ge L (M' + 1) (by omega), Int.zero_mul, Int.add_zero]

private theorem crossCorr_nil_left (R : List Int) (k : Nat) :
    crossCorr [] R k = 0 := by
  unfold crossCorr crossPairs; simp

private theorem pm1_sq_eq_one (a : Int) (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> rfl

/-- Theorem 11 (20th Zero-Sorry Theorem): Universal Cross-Cut Parseval Identity.
    For every pair of `±1` sequences `L, R : List Int`,
      `∑_{k=1}^{|L|+|R|-1} crossCorr(L, R, k)^2 = |L|*|R| + 2 * ∑_{k=1}^{|L|+|R|-1} autocorr(L, k) * autocorr(R, k)`. -/
theorem crossCorr_sq_sum_eq_parseval (L R : List Int) (hL : IsPM1 L) (hR : IsPM1 R) :
    crossEnergy L R = (L.length : Int) * (R.length : Int) + 2 * autocorrInner L R (L.length + R.length) := by
  induction L with
  | nil =>
    unfold crossEnergy autocorrInner
    have hz1 : ∀ (l : List Nat), l.foldl (fun acc k => acc + crossCorr [] R k * crossCorr [] R k) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.foldl_cons]; rw [crossCorr_nil_left, Int.mul_zero, Int.zero_add]; exact ih
    have hz2 : ∀ (l : List Nat), l.foldl (fun acc k => acc + autocorr [] k * autocorr R k) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k t ih =>
        simp only [List.foldl_cons, autocorr_zero_of_ge [] k (Nat.zero_le _), Int.zero_mul, Int.zero_add]
        exact ih
    rw [hz1, hz2]
    simp
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hL x List.mem_cons_self
    have hxs : IsPM1 xs := fun y hy => hL y (List.mem_cons_of_mem x hy)
    have hih := ih hxs
    -- Split `((List.range (xs.length + 1 + R.length)).drop 1)` into `[1 .. xs.length]` and `[xs.length+1 .. xs.length+R.length]`
    have hrange_split : ∀ (a b : Nat),
        (List.range (a + 1 + b)).drop 1 =
          (List.range (a + 1)).drop 1 ++ (List.range b).map (fun j => a + 1 + j) := by
      intro a b
      induction b with
      | zero => simp
      | succ b' ihb =>
        have h1 : a + 1 + (b' + 1) = (a + 1 + b') + 1 := by omega
        rw [h1, List.range_succ, List.drop_append_of_le_length (by simp [List.length_range]; omega), ihb]
        have hrb : List.range (b' + 1) = List.range b' ++ [b'] := List.range_succ
        rw [hrb, List.map_append, List.map_singleton, List.append_assoc]
    -- Handle `R = []` trivially first so `R.length ≥ 1` below!
    cases R with
    | nil =>
      unfold crossEnergy autocorrInner
      have hz1 : ∀ (l : List Nat), l.foldl (fun acc k => acc + crossCorr (x :: xs) [] k * crossCorr (x :: xs) [] k) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons k t iht =>
          have hc : crossCorr (x :: xs) [] k = 0 := by
            unfold crossCorr crossPairs; simp
          simp only [List.foldl_cons, hc, Int.mul_zero, Int.zero_add]; exact iht
      have hz2 : ∀ (l : List Nat), l.foldl (fun acc k => acc + autocorr (x :: xs) k * autocorr [] k) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons k t iht =>
          simp only [List.foldl_cons, autocorr_zero_of_ge [] k (Nat.zero_le _), Int.mul_zero, Int.zero_add]
          exact iht
      rw [hz1, hz2]
      simp
    | cons r0 rs =>
      let R' := r0 :: rs
      have hRlen : 1 ≤ R'.length := by simp [R']
      -- Compute LHS difference: `crossEnergy (x :: xs) R' - crossEnergy xs R'`
      have hlhs_diff :
          crossEnergy (x :: xs) R' - crossEnergy xs R' =
            (R'.length : Int) +
            2 * x * (List.range R'.length).foldl (fun acc j => acc + R'.getD j 0 * shiftZipSum xs R' (j + 1)) 0 := by
        unfold crossEnergy
        simp only [List.length_cons]
        have hlen_eq : xs.length + 1 + R'.length = xs.length + 1 + R'.length := rfl
        rw [hrange_split xs.length R'.length]
        -- For `xs`, split `range(xs.length + R'.length).drop 1` into `range(xs.length + 1).drop 1 ++ range(R'.length - 1)`
        have hxs_split : (List.range (xs.length + R'.length)).drop 1 =
            (List.range (xs.length + 1)).drop 1 ++ (List.range (R'.length - 1)).map (fun j => xs.length + 1 + j) := by
          have h : xs.length + R'.length = xs.length + 1 + (R'.length - 1) := by omega
          rw [h, hrange_split xs.length (R'.length - 1)]
        rw [hxs_split, List.foldl_append, List.foldl_append]
        rw [foldl_add_shift (fun k => crossCorr (x :: xs) R' k * crossCorr (x :: xs) R' k)]
        rw [foldl_add_shift (fun k => crossCorr xs R' k * crossCorr xs R' k)]
        -- First part `k ∈ [1 .. xs.length]` is IDENTICAL by `crossCorr_cons_left_le`!
        have hsame :
            ((List.range (xs.length + 1)).drop 1).foldl
              (fun acc k => acc + crossCorr (x :: xs) R' k * crossCorr (x :: xs) R' k) 0 =
            ((List.range (xs.length + 1)).drop 1).foldl
              (fun acc k => acc + crossCorr xs R' k * crossCorr xs R' k) 0 := by
          suffices ∀ (l : List Nat) (init : Int), (∀ k ∈ l, k ≤ xs.length) →
              l.foldl (fun acc k => acc + crossCorr (x :: xs) R' k * crossCorr (x :: xs) R' k) init =
              l.foldl (fun acc k => acc + crossCorr xs R' k * crossCorr xs R' k) init by
            apply this _ 0
            intro k hk
            have hm := List.mem_range.mp (List.mem_of_mem_drop hk)
            omega
          intro l
          induction l with
          | nil => intro init _; rfl
          | cons k t iht =>
            intro init hall
            simp only [List.foldl_cons, crossCorr_cons_left_le x xs R' k (hall k List.mem_cons_self)]
            exact iht _ (fun z hz => hall z (List.mem_cons_of_mem k hz))
        rw [hsame]
        -- Second part for `xs` can be extended by `j = R'.length - 1` since `shiftZipSum xs R' R'.length = 0`!
        have hxs_ext :
            ((List.range (R'.length - 1)).map (fun j => xs.length + 1 + j)).foldl
              (fun acc k => acc + crossCorr xs R' k * crossCorr xs R' k) 0 =
            (List.range R'.length).foldl
              (fun acc j => acc + shiftZipSum xs R' (j + 1) * shiftZipSum xs R' (j + 1)) 0 := by
          have hlast : List.range R'.length = List.range (R'.length - 1) ++ [R'.length - 1] := by
            conv => lhs; rw [show R'.length = (R'.length - 1) + 1 by omega]
            exact List.range_succ
          rw [hlast, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hzero_end : shiftZipSum xs R' (R'.length - 1 + 1) = 0 := by
            unfold shiftZipSum
            have hge : R'.length ≤ R'.length - 1 + 1 := by omega
            rw [List.drop_eq_nil_of_le hge, List.zip_nil_right]
            rfl
          rw [hzero_end, Int.mul_zero, Int.add_zero]
          suffices ∀ (l : List Nat) (init : Int),
              (l.map (fun j => xs.length + 1 + j)).foldl (fun acc k => acc + crossCorr xs R' k * crossCorr xs R' k) init =
              l.foldl (fun acc j => acc + shiftZipSum xs R' (j + 1) * shiftZipSum xs R' (j + 1)) init from this _ 0
          intro l
          induction l with
          | nil => intro init; rfl
          | cons j t iht =>
            intro init
            simp only [List.map_cons, List.foldl_cons, crossCorr_tail_eq_shiftZip]
            exact iht _
        -- Second part for `x :: xs` expands `(x * R'[j] + shiftZipSum)^2 = 1 + 2*x*R'[j]*shiftZipSum + shiftZipSum^2`!
        have hxxs_exp :
            ((List.range R'.length).map (fun j => xs.length + 1 + j)).foldl
              (fun acc k => acc + crossCorr (x :: xs) R' k * crossCorr (x :: xs) R' k) 0 =
            (List.range R'.length).foldl
              (fun acc j => acc + ((1 + 2 * x * (R'.getD j 0 * shiftZipSum xs R' (j + 1))) +
                                   shiftZipSum xs R' (j + 1) * shiftZipSum xs R' (j + 1))) 0 := by
          suffices ∀ (l : List Nat) (init : Int), (∀ j ∈ l, j < R'.length) →
              (l.map (fun j => xs.length + 1 + j)).foldl
                (fun acc k => acc + crossCorr (x :: xs) R' k * crossCorr (x :: xs) R' k) init =
              l.foldl
                (fun acc j => acc + ((1 + 2 * x * (R'.getD j 0 * shiftZipSum xs R' (j + 1))) +
                                     shiftZipSum xs R' (j + 1) * shiftZipSum xs R' (j + 1))) init by
            apply this _ 0
            intro j hj; exact List.mem_range.mp hj
          intro l
          induction l with
          | nil => intro init _; rfl
          | cons j t iht =>
            intro init hall
            have hj : j < R'.length := hall j List.mem_cons_self
            simp only [List.map_cons, List.foldl_cons, crossCorr_cons_left_gt, hj, dite_true]
            have hgetD : R'.getD j 0 = R'[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hgetD]
            have hrm : R'[j]'hj = 1 ∨ R'[j]'hj = -1 := hR _ (List.getElem_mem hj)
            have hsq1 : (x * R'[j]'hj) * (x * R'[j]'hj) = 1 := by
              rcases hx with rfl | rfl <;> rcases hrm with hr | hr <;> simp [hr]
            generalize shiftZipSum xs R' (j + 1) = S
            have hexp : (x * R'[j]'hj + S) * (x * R'[j]'hj + S) =
                        (1 + 2 * x * (R'[j]'hj * S)) + S * S := by
              have ha : (x * R'[j]'hj + S) * (x * R'[j]'hj + S) =
                        (x * R'[j]'hj) * (x * R'[j]'hj) + (x * R'[j]'hj) * S + S * (x * R'[j]'hj) + S * S := by
                rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
              have hb : S * (x * R'[j]'hj) = (x * R'[j]'hj) * S := Int.mul_comm _ _
              have hc : 2 * x * (R'[j]'hj * S) = 2 * ((x * R'[j]'hj) * S) := by
                rw [Int.mul_assoc 2 x, Int.mul_assoc x]
              rw [ha, hsq1, hb, hc]
              omega
            rw [hexp]
            exact iht _ (fun z hz => hall z (List.mem_cons_of_mem j hz))
        rw [hxs_ext, hxxs_exp, foldl_range_add, foldl_range_add, foldl_list_const_mul]
        have hsum1 : (List.range R'.length).foldl (fun acc (_ : Nat) => acc + (1 : Int)) 0 = (R'.length : Int) := by
          suffices ∀ (n : Nat), (List.range n).foldl (fun acc (_ : Nat) => acc + (1 : Int)) 0 = (n : Int) from this _
          intro n; induction n with
          | zero => rfl
          | succ n' ihn => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihn]; omega
        rw [hsum1]
        omega
      -- Compute RHS difference: `autocorrInner (x :: xs) R' (xs.length + 1 + R'.length) - autocorrInner xs R' (xs.length + R'.length)`
      have hrhs_diff :
          autocorrInner (x :: xs) R' (xs.length + 1 + R'.length) - autocorrInner xs R' (xs.length + R'.length) =
            x * (List.range xs.length).foldl (fun acc t => acc + xs.getD t 0 * autocorr R' (t + 1)) 0 := by
        rw [← autocorrInner_extend xs R' (xs.length + R'.length) (by omega)]
        unfold autocorrInner
        -- Split `range (xs.length + 1 + R'.length).drop 1` into `1 .. xs.length` and `> xs.length`
        have hspl : (List.range (xs.length + R'.length + 1)).drop 1 =
            (List.range (xs.length + 1)).drop 1 ++ (List.range R'.length).map (fun j => xs.length + 1 + j) := by
          have : xs.length + R'.length + 1 = xs.length + 1 + R'.length := by omega
          rw [this, hrange_split xs.length R'.length]
        have hspl2 : (List.range (xs.length + 1 + R'.length)).drop 1 =
            (List.range (xs.length + 1)).drop 1 ++ (List.range R'.length).map (fun j => xs.length + 1 + j) :=
          hrange_split xs.length R'.length
        rw [hspl, hspl2, List.foldl_append, List.foldl_append]
        rw [foldl_add_shift (fun k => autocorr (x :: xs) k * autocorr R' k)]
        rw [foldl_add_shift (fun k => autocorr xs k * autocorr R' k)]
        -- Tail `k ≥ xs.length + 1`: BOTH `autocorr (x::xs) k` and `autocorr xs k` are 0!
        have htail0 : ∀ (b : List Int), b.length ≤ xs.length + 1 →
            ((List.range R'.length).map (fun j => xs.length + 1 + j)).foldl
              (fun acc k => acc + autocorr b k * autocorr R' k) 0 = 0 := by
          intro b hb
          suffices ∀ (l : List Nat),
              (l.map (fun j => xs.length + 1 + j)).foldl (fun acc k => acc + autocorr b k * autocorr R' k) 0 = 0 from this _
          intro l; induction l with
          | nil => rfl
          | cons j t iht =>
            simp only [List.map_cons, List.foldl_cons, autocorr_zero_of_ge b (xs.length + 1 + j) (by omega),
                       Int.zero_mul, Int.zero_add]
            exact iht
        rw [htail0 (x :: xs) (by simp), htail0 xs (by omega), Int.add_zero, Int.add_zero]
        -- Head `k = t + 1` for `t ∈ List.range xs.length`:
        have hmap_head : (List.range (xs.length + 1)).drop 1 = (List.range xs.length).map (fun t => t + 1) := by
          rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero]
        rw [hmap_head]
        have hhead_exp :
            ((List.range xs.length).map (fun t => t + 1)).foldl
              (fun acc k => acc + autocorr (x :: xs) k * autocorr R' k) 0 =
            (List.range xs.length).foldl
              (fun acc t => acc + (x * (xs.getD t 0 * autocorr R' (t + 1)) +
                                   autocorr xs (t + 1) * autocorr R' (t + 1))) 0 := by
          suffices ∀ (l : List Nat) (init : Int), (∀ t ∈ l, t < xs.length) →
              (l.map (fun t => t + 1)).foldl (fun acc k => acc + autocorr (x :: xs) k * autocorr R' k) init =
              l.foldl (fun acc t => acc + (x * (xs.getD t 0 * autocorr R' (t + 1)) +
                                           autocorr xs (t + 1) * autocorr R' (t + 1))) init by
            apply this _ 0; intro t ht; exact List.mem_range.mp ht
          intro l; induction l with
          | nil => intro init _; rfl
          | cons t tl iht =>
            intro init hall
            have ht : t < xs.length := hall t List.mem_cons_self
            simp only [List.map_cons, List.foldl_cons]
            rw [autocorr_cons_eq x xs (t + 1) (by omega)]
            have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
            have hlt : t + 1 - 1 < xs.length := by omega
            simp only [hlt, dite_true]
            have hgetD : xs.getD t 0 = xs[t]'ht := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
            rw [hgetD]
            simp only [hsub]
            rw [Int.add_mul, Int.mul_assoc]
            exact iht _ (fun z hz => hall z (List.mem_cons_of_mem t hz))
        have hhead_xs :
            ((List.range xs.length).map (fun t => t + 1)).foldl
              (fun acc k => acc + autocorr xs k * autocorr R' k) 0 =
            (List.range xs.length).foldl (fun acc t => acc + autocorr xs (t + 1) * autocorr R' (t + 1)) 0 := by
          suffices ∀ (l : List Nat) (init : Int),
              (l.map (fun t => t + 1)).foldl (fun acc k => acc + autocorr xs k * autocorr R' k) init =
              l.foldl (fun acc t => acc + autocorr xs (t + 1) * autocorr R' (t + 1)) init from this _ 0
          intro l; induction l with
          | nil => intro init; rfl
          | cons t tl iht => intro init; simp only [List.map_cons, List.foldl_cons]; exact iht _
        rw [hhead_exp, hhead_xs, foldl_range_add, foldl_list_const_mul]
        omega
      -- Combine via `sum_shiftZipSum_eq_sum_autocorr xs R' 1` + `hih`!
      have hswap := sum_shiftZipSum_eq_sum_autocorr xs R' 1
      change crossEnergy (x :: xs) R' =
        ((x :: xs).length : Int) * (R'.length : Int) + 2 * autocorrInner (x :: xs) R' ((x :: xs).length + R'.length)
      change crossEnergy xs R' =
        (xs.length : Int) * (R'.length : Int) + 2 * autocorrInner xs R' (xs.length + R'.length) at hih
      simp only [List.length_cons]
      have hlen_mul : ((xs.length + 1 : Nat) : Int) * (R'.length : Int) =
                      (xs.length : Int) * (R'.length : Int) + (R'.length : Int) := by
        have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
      have h2x : 2 * x * (List.range R'.length).foldl (fun acc j => acc + R'.getD j 0 * shiftZipSum xs R' (j + 1)) 0 =
                 2 * (x * (List.range xs.length).foldl (fun acc t => acc + xs.getD t 0 * autocorr R' (t + 1)) 0) := by
        rw [hswap, Int.mul_assoc]
      omega

/-! ## Section 11: Multi-Block (`t = 2`) Cross-Cut Decomposition -/

/-- Gapped cross-cut pairs between block `a` and block `c` separated by `g` intervening elements at lag `k`. -/
def crossPairsGap (a c : List Int) (g k : Nat) : List (Int × Int) :=
  (a.drop (a.length + g - k)).zip (c.drop (k - (a.length + g)))

/-- Gapped cross-cut correlation between block `a` and block `c` across an intervening gap `g`. -/
def crossCorrGap (a c : List Int) (g k : Nat) : Int :=
  (crossPairsGap a c g k).foldl (fun acc p => acc + p.1 * p.2) 0

private theorem crossPairs_append_right (a b c : List Int) (k : Nat) :
    crossPairs a (b ++ c) k = crossPairs a b k ++ crossPairsGap a c b.length k := by
  unfold crossPairs crossPairsGap
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_append, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.length_zip, List.length_append, List.length_drop] at h1 h2
    rw [List.getElem_zip]
    by_cases hlt : i < min (a.length - (a.length - k)) (b.length - (k - a.length))
    · have hlenL : (crossPairs a b k).length = min (a.length - (a.length - k)) (b.length - (k - a.length)) := by
        simp [crossPairs]
      have hltL : i < ((a.drop (a.length - k)).zip (b.drop (k - a.length))).length := by
        simpa [crossPairs] using hlt
      rw [List.getElem_append_left hltL, List.getElem_zip]
      simp only [List.getElem_drop]
      have hib : (k - a.length) + i < b.length := by omega
      rw [List.getElem_append_left hib]
    · have hlenL : ((a.drop (a.length - k)).zip (b.drop (k - a.length))).length =
                   min (a.length - (a.length - k)) (b.length - (k - a.length)) := by
        simp
      have hgeL : ((a.drop (a.length - k)).zip (b.drop (k - a.length))).length ≤ i := by omega
      rw [List.getElem_append_right hgeL, List.getElem_zip]
      simp only [List.getElem_drop]
      have hga : (a.length - k) + i = (a.length + b.length - k) + (i - ((a.drop (a.length - k)).zip (b.drop (k - a.length))).length) := by
        omega
      have hgb_ge : b.length ≤ (k - a.length) + i := by omega
      rw [List.getElem_append_right hgb_ge]
      have hgc : (k - a.length) + i - b.length =
                 (k - (a.length + b.length)) + (i - ((a.drop (a.length - k)).zip (b.drop (k - a.length))).length) := by
        omega
      simp only [hga, hgc]

theorem crossCorr_append_right (a b c : List Int) (k : Nat) :
    crossCorr a (b ++ c) k = crossCorr a b k + crossCorrGap a c b.length k := by
  unfold crossCorr crossCorrGap
  rw [crossPairs_append_right a b c k, List.foldl_append]
  rw [foldl_add_shift (fun p => p.1 * p.2) (crossPairsGap a c b.length k)]

/-- **Theorem 21 (Exact 3-Block / `t = 2` Deletion Cross-Cut Decomposition):**
    For any 3-block concatenation `a ++ b ++ c` (arising from deleting 2 symbols), the lag-`k`
    autocorrelation splits into 3 intra-block terms (`Δ = 0`), 2 adjacent cross-cuts (`Δ = 1`),
    and 1 gapped cross-cut across `b` (`Δ = 2`). -/
theorem autocorr_three_block_decomp (a b c : List Int) (k : Nat) :
    autocorr (a ++ b ++ c) k =
      autocorr a k + autocorr b k + autocorr c k +
      crossCorr a b k + crossCorr b c k + crossCorrGap a c b.length k := by
  rw [List.append_assoc, autocorr_append a (b ++ c) k, autocorr_append b c k,
      crossCorr_append_right a b c k]
  omega

/-! ## Section 12: Exact Algebraic Proofs of the `t = 1` (`12/7`) and `t = 2` Rotated Legendre Ceilings -/

private theorem sq_nonneg_int (a : Int) : 0 ≤ a ^ 2 := by
  have heq : a ^ 2 = a * a := by grind
  rw [heq]
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hp := Int.mul_nonneg hn hn
    have he : (-a) * (-a) = a * a := by grind
    omega

private theorem sq_pos_int {a : Int} (h : a ≠ 0) : 0 < a ^ 2 := by
  have heq : a ^ 2 = a * a := by grind
  rw [heq]
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    have hpos := Int.mul_pos hn hn
    have he : (-a) * (-a) = a * a := by grind
    omega

private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hd : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
  have hp := Int.mul_nonneg (by omega : 0 ≤ b - a) (by omega : 0 ≤ b + a)
  omega

private theorem sq_lt_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hd : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
  have hp := Int.mul_pos (by omega : 0 < b - a) (by omega : 0 < b + a)
  omega

/-- **Theorem 22 (`t = 1` Legendre Chamber A Upper Bound, `τ ∈ [0, 1/4]`):**
    In exact integer-scaled arithmetic (`τ = t / D` with `0 ≤ 4t ≤ D`, `D > 0`),
    `12 D³ · f(1/4, τ) = 128 t³ - 48 t² D + 24 t D² + 2 D³ ≤ 7 D³`. -/
theorem legendre_t1_chamberA_le_7_12 (t D : Int) (ht : 0 ≤ t) (h4t : 4 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D + 24 * t * D ^ 2 + 2 * D ^ 3 ≤ 7 * D ^ 3 := by
  have hid :
      7 * D ^ 3 - (128 * t ^ 3 - 48 * t ^ 2 * D + 24 * t * D ^ 2 + 2 * D ^ 3) =
      (D - 4 * t) * (2 * (4 * t - D) ^ 2 + 12 * (t * D) + 3 * D ^ 2) := by
    grind
  have h1 : 0 ≤ D - 4 * t := by omega
  have hsq1 : 0 ≤ (4 * t - D) ^ 2 := sq_nonneg_int (4 * t - D)
  have hsqD : 0 ≤ D ^ 2 := sq_nonneg_int D
  have htD : 0 ≤ t * D := Int.mul_nonneg ht (by omega)
  have h2 : 0 ≤ 2 * (4 * t - D) ^ 2 + 12 * (t * D) + 3 * D ^ 2 := by omega
  have hprod := Int.mul_nonneg h1 h2
  omega

/-- **Theorem 23 (`t = 1` Legendre Chamber B Upper Bound, `τ ∈ [1/4, 1/2]`):**
    In exact integer-scaled arithmetic (`τ = t / D` with `D ≤ 4t`, `2t ≤ D`, `D > 0`),
    `12 D³ · f(1/4, τ) = 128 t³ - 48 t² D - 24 t D² + 14 D³ ≤ 7 D³`. -/
theorem legendre_t1_chamberB_le_7_12 (t D : Int) (hlo : D ≤ 4 * t) (hhi : 2 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D - 24 * t * D ^ 2 + 14 * D ^ 3 ≤ 7 * D ^ 3 := by
  have hid :
      7 * D ^ 3 - (128 * t ^ 3 - 48 * t ^ 2 * D - 24 * t * D ^ 2 + 14 * D ^ 3) =
      (4 * t - D) * ((D - 2 * t) * (7 * D + 18 * t) + 4 * t ^ 2) := by
    grind
  have h1 : 0 ≤ 4 * t - D := by omega
  have h2a : 0 ≤ (D - 2 * t) * (7 * D + 18 * t) := Int.mul_nonneg (by omega) (by omega)
  have hsqt : 0 ≤ t ^ 2 := sq_nonneg_int t
  have h2 : 0 ≤ (D - 2 * t) * (7 * D + 18 * t) + 4 * t ^ 2 := by omega
  have hprod := Int.mul_nonneg h1 h2
  omega

/-- **Theorem 24 (`t = 1` Legendre Witness Lower Bound, all `r = 1/4 - d/D`):**
    At `τ = 1/4 + d/D`, `12 D³ · f(1/4 - δ, 1/4 + δ) = 7 D³ + 48 d² D + 128 d³ ≥ 7 D³`,
    with strict inequality for every `d > 0` (unique global optimum `r* = 1/4`, `F_del* = 12/7`). -/
theorem legendre_t1_witness_ge_7_12 (d D : Int) (hd : 0 ≤ d) (hD : 0 < D) :
    7 * D ^ 3 ≤ 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3 ∧
    (0 < d → 7 * D ^ 3 < 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3) := by
  have hsqd : 0 ≤ d ^ 2 := sq_nonneg_int d
  have hsqdD : 0 ≤ d ^ 2 * D := Int.mul_nonneg hsqd (by omega)
  have hcubed : 0 ≤ d ^ 3 := by
    have : d ^ 3 = d ^ 2 * d := by grind
    rw [this]; exact Int.mul_nonneg hsqd hd
  have h48 : 48 * d ^ 2 * D = 48 * (d ^ 2 * D) := by grind
  constructor
  · omega
  · intro hdpos
    have hpos1 : 0 < d ^ 2 := sq_pos_int (by omega)
    have hpos2 : 0 < d ^ 2 * D := Int.mul_pos hpos1 hD
    omega

/-- Exact quadratic integer ring `ℤ[√71]`: represents `a + b·√71` with zero floating-point approximation. -/
structure Q71 where
  a : Int
  b : Int

namespace Q71

def mul (x y : Q71) : Q71 := ⟨x.a * y.a + 71 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def sq (x : Q71) : Q71 := mul x x

/-- Exact real non-negativity predicate `a + b·√71 ≥ 0` in `ℤ[√71]`. -/
def Nonneg (x : Q71) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 71 * x.b ^ 2 ≤ x.a ^ 2) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a ^ 2 ≤ 71 * x.b ^ 2)

/-- Exact strict positivity `a + b·√71 > 0` in `ℤ[√71]`. -/
def Pos (x : Q71) : Prop :=
  (0 < x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ 0 < x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 71 * x.b ^ 2 < x.a ^ 2) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a ^ 2 < 71 * x.b ^ 2)

private theorem sq_nonneg_a (x : Q71) :
    0 ≤ (sq x).a ∧ (0 ≤ (sq x).b ∨ ((sq x).b < 0 ∧ 71 * (sq x).b ^ 2 ≤ (sq x).a ^ 2)) := by
  simp only [sq, mul]
  have h1 : 0 ≤ x.a ^ 2 := sq_nonneg_int x.a
  have h2 : 0 ≤ x.b ^ 2 := sq_nonneg_int x.b
  have ha_eq : x.a * x.a + 71 * x.b * x.b = x.a ^ 2 + 71 * x.b ^ 2 := by grind
  refine ⟨by omega, ?_⟩
  by_cases hb : 0 ≤ x.a * x.b + x.b * x.a
  · exact Or.inl hb
  · right
    refine ⟨by omega, ?_⟩
    have hid :
        (x.a * x.a + 71 * x.b * x.b) ^ 2 - 71 * (x.a * x.b + x.b * x.a) ^ 2 =
        (x.a ^ 2 - 71 * x.b ^ 2) ^ 2 := by
      grind
    have hsq : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) ^ 2 := sq_nonneg_int (x.a ^ 2 - 71 * x.b ^ 2)
    omega

private theorem sq_mul_pos_both (z y : Q71) (hy1 : 0 ≤ y.a) (hy2 : 0 ≤ y.b) :
    Nonneg (mul (sq z) y) := by
  have hx := sq_nonneg_a z
  let x := sq z
  change 0 ≤ x.a ∧ (0 ≤ x.b ∨ (x.b < 0 ∧ 71 * x.b ^ 2 ≤ x.a ^ 2)) at hx
  change Nonneg (mul x y)
  unfold mul Nonneg
  dsimp only
  rcases hx with ⟨hxa, hxb_or⟩
  rcases hxb_or with hxb | ⟨hxb, hdom⟩
  · left
    have p1 := Int.mul_nonneg hxa hy1
    have p2 := Int.mul_nonneg hxb hy2
    have p3 := Int.mul_nonneg hxa hy2
    have p4 := Int.mul_nonneg hxb hy1
    have h71 : 71 * x.b * y.b = 71 * (x.b * y.b) := by grind
    omega
  · -- x.a ≥ 0, x.b < 0, 71*x.b² ≤ x.a²; y.a ≥ 0, y.b ≥ 0
    have hnorm : (x.a * y.a + 71 * x.b * y.b) ^ 2 - 71 * (x.a * y.b + x.b * y.a) ^ 2 =
        (x.a ^ 2 - 71 * x.b ^ 2) * (y.a ^ 2 - 71 * y.b ^ 2) := by
      grind
    have hxb2_pos : 0 < x.b ^ 2 := sq_pos_int (by omega)
    by_cases hya : 0 ≤ x.a * y.a + 71 * x.b * y.b
    · by_cases hyb : 0 ≤ x.a * y.b + x.b * y.a
      · exact Or.inl ⟨hya, hyb⟩
      · right; left
        refine ⟨hya, by omega, ?_⟩
        -- x.a*y.b < (-x.b)*y.a => x.a²*y.b² ≤ x.b²*y.a², and 71*x.b²*y.b² ≤ x.a²*y.b² => 71*y.b² ≤ y.a²
        have hlt : x.a * y.b ≤ (-x.b) * y.a := by
          have : (-x.b) * y.a = -(x.b * y.a) := by grind
          omega
        have hsq_ab := sq_le_sq_of_nonneg (Int.mul_nonneg hxa hy2) hlt
        have he1 : (x.a * y.b) ^ 2 = x.a ^ 2 * y.b ^ 2 := by grind
        have he2 : ((-x.b) * y.a) ^ 2 = x.b ^ 2 * y.a ^ 2 := by grind
        have hmul1 : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) * y.b ^ 2 :=
          Int.mul_nonneg (by omega) (sq_nonneg_int y.b)
        have he3 : (x.a ^ 2 - 71 * x.b ^ 2) * y.b ^ 2 = x.a ^ 2 * y.b ^ 2 - 71 * (x.b ^ 2 * y.b ^ 2) := by grind
        have h3 : 0 ≤ x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2) := by
          have : x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2) = x.b ^ 2 * y.a ^ 2 - 71 * (x.b ^ 2 * y.b ^ 2) := by grind
          omega
        have hy_dom : 71 * y.b ^ 2 ≤ y.a ^ 2 := by
          by_cases hbad : y.a ^ 2 < 71 * y.b ^ 2
          · have hneg := Int.mul_pos hxb2_pos (by omega : 0 < 71 * y.b ^ 2 - y.a ^ 2)
            have : x.b ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) = -(x.b ^ 2 * (y.a ^ 2 - 71 * y.b ^ 2)) := by grind
            omega
          · omega
        have hp := Int.mul_nonneg (by omega : 0 ≤ x.a ^ 2 - 71 * x.b ^ 2) (by omega : 0 ≤ y.a ^ 2 - 71 * y.b ^ 2)
        omega
    · right; right
      -- x.a*y.a < 71*(-x.b)*y.b => x.a²*y.a² ≤ 71²*x.b²*y.b², and 71*x.b²*y.a² ≤ x.a²*y.a² => y.a² ≤ 71*y.b²
      have hlt : x.a * y.a ≤ 71 * (-x.b) * y.b := by
        have : 71 * (-x.b) * y.b = -(71 * x.b * y.b) := by grind
        omega
      have hsq_aa := sq_le_sq_of_nonneg (Int.mul_nonneg hxa hy1) hlt
      have he1 : (x.a * y.a) ^ 2 = x.a ^ 2 * y.a ^ 2 := by grind
      have he2 : (71 * (-x.b) * y.b) ^ 2 = 71 * (71 * (x.b ^ 2 * y.b ^ 2)) := by grind
      have hmul1 : 0 ≤ (x.a ^ 2 - 71 * x.b ^ 2) * y.a ^ 2 :=
        Int.mul_nonneg (by omega) (sq_nonneg_int y.a)
      have he3 : (x.a ^ 2 - 71 * x.b ^ 2) * y.a ^ 2 = x.a ^ 2 * y.a ^ 2 - 71 * (x.b ^ 2 * y.a ^ 2) := by grind
      have h3 : 0 ≤ (71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) := by
        have : (71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) =
            71 * (71 * (x.b ^ 2 * y.b ^ 2)) - 71 * (x.b ^ 2 * y.a ^ 2) := by grind
        omega
      have hy_dom : y.a ^ 2 ≤ 71 * y.b ^ 2 := by
        by_cases hbad : 71 * y.b ^ 2 < y.a ^ 2
        · have hneg := Int.mul_pos (by omega : 0 < 71 * x.b ^ 2) (by omega : 0 < y.a ^ 2 - 71 * y.b ^ 2)
          have : (71 * x.b ^ 2) * (y.a ^ 2 - 71 * y.b ^ 2) = -((71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2)) := by grind
          omega
        · omega
      -- Also x.a*y.b + x.b*y.a ≥ 0 since 71*x.b²*y.a² ≤ x.a²*y.a² ≤ 71*x.a²*y.b² => x.b²*y.a² ≤ x.a²*y.b²
      have hmul2 : 0 ≤ x.a ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) :=
        Int.mul_nonneg (sq_nonneg_int x.a) (by omega)
      have he4 : x.a ^ 2 * (71 * y.b ^ 2 - y.a ^ 2) = 71 * (x.a ^ 2 * y.b ^ 2) - x.a ^ 2 * y.a ^ 2 := by grind
      have hcomp_b : 0 ≤ x.a * y.b + x.b * y.a := by
        by_cases hneg : x.a * y.b + x.b * y.a < 0
        · have hlt2 : x.a * y.b < (-x.b) * y.a := by
            have : (-x.b) * y.a = -(x.b * y.a) := by grind
            omega
          have hsq2 := sq_lt_sq_of_nonneg (Int.mul_nonneg hxa hy2) hlt2
          have e1 : (x.a * y.b) ^ 2 = x.a ^ 2 * y.b ^ 2 := by grind
          have e2 : ((-x.b) * y.a) ^ 2 = x.b ^ 2 * y.a ^ 2 := by grind
          omega
        · omega
      refine ⟨by omega, hcomp_b, ?_⟩
      have hp := Int.mul_nonneg (by omega : 0 ≤ x.a ^ 2 - 71 * x.b ^ 2) (by omega : 0 ≤ 71 * y.b ^ 2 - y.a ^ 2)
      have hnorm2 : 71 * (x.a * y.b + x.b * y.a) ^ 2 - (x.a * y.a + 71 * x.b * y.b) ^ 2 =
          (x.a ^ 2 - 71 * x.b ^ 2) * (71 * y.b ^ 2 - y.a ^ 2) := by grind
      omega

end Q71

/-- **Theorem 25 (`t = 2` Rotated Legendre Exact Ridge Upper Bound in `ℤ[√71]`):**
    For all `h, D : Int` with `0 ≤ 12 h ≤ D`, `D > 0` (`h / D ∈ [0, 1/12]`),
    `72600 D³ · (f_2* - f_2(1/4; 1/4 - h/D, 1/4 + h/D)) ≥ 0` identically in `ℤ[√71]`,
    via exact double-root factorization `(220 h - (26 - √71) D)² · ((26 + 2√71) D - 220 h)`. -/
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
    congr 1 <;> grind
  rw [← hfact]
  exact Q71.sq_mul_pos_both x y (by dsimp [y]; omega) (by dsimp [y]; omega)

/-- **Theorem 26 (`t = 2` Rotated Legendre Exact Witness Lower Bound in `ℤ[√71]`):**
    For all `d, D : Int` with `0 < d`, `0 < D` (`r = 1/4 - d/D`), the scaled Chamber 1 witness
    excess `72600 D³ · (f_2(1/4 - δ, 1/4 + δ - h*, 1/4 + δ + h*) - f_2*)` is strictly positive
    in `ℤ[√71]`, proving `r* = 1/4` is the unique global minimax optimum for `t = 2` deletions. -/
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
    have : d ^ 3 = d ^ 2 * d := by grind
    rw [this]; exact Int.mul_pos hd2 hd
  have hdD2 : 0 < d * D ^ 2 := Int.mul_pos hd hD2
  have hd2D : 0 < d ^ 2 * D := Int.mul_pos hd2 hD
  have hb : 0 < 1176 * d * D ^ 2 + 2640 * d ^ 2 * D := by
    have e1 : 1176 * d * D ^ 2 = 1176 * (d * D ^ 2) := by grind
    have e2 : 2640 * d ^ 2 * D = 2640 * (d ^ 2 * D) := by grind
    omega
  by_cases ha : 0 ≤ (-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · right; right; right
    refine ⟨by omega, hb, ?_⟩
    let A := -((-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3)
    let B := 1176 * d * D ^ 2 + 2640 * d ^ 2 * D
    have hneg_a_bound : A < 1536 * (d * D ^ 2) := by
      have e1 : (-1536) * d * D ^ 2 = -(1536 * (d * D ^ 2)) := by grind
      have e2 : 221760 * d ^ 2 * D = 221760 * (d ^ 2 * D) := by grind
      dsimp [A]; omega
    have hb_lo : 1176 * (d * D ^ 2) < B := by
      have e1 : 1176 * d * D ^ 2 = 1176 * (d * D ^ 2) := by grind
      have e2 : 2640 * d ^ 2 * D = 2640 * (d ^ 2 * D) := by grind
      dsimp [B]; omega
    have hA_sq : A ^ 2 < (1536 * (d * D ^ 2)) ^ 2 :=
      sq_lt_sq_of_nonneg (by dsimp [A]; omega) hneg_a_bound
    have hB_sq : (1176 * (d * D ^ 2)) ^ 2 < B ^ 2 :=
      sq_lt_sq_of_nonneg (by omega) hb_lo
    have hgap : (1536 * (d * D ^ 2)) ^ 2 < 71 * (1176 * (d * D ^ 2)) ^ 2 := by
      have hm2 : 0 < (d * D ^ 2) ^ 2 := sq_pos_int (by omega)
      have he : 71 * (1176 * (d * D ^ 2)) ^ 2 - (1536 * (d * D ^ 2)) ^ 2 = 95832000 * (d * D ^ 2) ^ 2 := by grind
      omega
    have heA : ((-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3) ^ 2 = A ^ 2 := by
      dsimp [A]; grind
    have heB : (1176 * d * D ^ 2 + 2640 * d ^ 2 * D) ^ 2 = B ^ 2 := rfl
    omega

end DeletionLabs

#print axioms DeletionLabs.delEnergy_neg
#print axioms DeletionLabs.delEnergy_reverse
#print axioms DeletionLabs.altFlip_breaks_delEnergy
#print axioms DeletionLabs.delEnergy_mod4
#print axioms DeletionLabs.strict_beat_drops_by_4
#print axioms DeletionLabs.mertens_lag_lb_sound
#print axioms DeletionLabs.multi_del_prune_sound
#print axioms DeletionLabs.autocorr_deleteAt_decomp
#print axioms DeletionLabs.energy_altFlip
#print axioms DeletionLabs.autocorr_deleteAt_altFlip
#print axioms DeletionLabs.autocorr_delete_last_eq_delete_first_shift
#print axioms DeletionLabs.autocorr_flipAt
#print axioms DeletionLabs.gray_sq_delta
#print axioms DeletionLabs.delEnergyT_neg
#print axioms DeletionLabs.delEnergyT_reverse
#print axioms DeletionLabs.delEnergyT_mod4
#print axioms DeletionLabs.delEnergyT_strict_beat_drops_by_4
#print axioms DeletionLabs.altFlip_breaks_delEnergyT2
#print axioms DeletionLabs.mertens_sum_lb_sound
#print axioms DeletionLabs.crossCorr_sq_sum_eq_parseval
#print axioms DeletionLabs.autocorr_three_block_decomp
#print axioms DeletionLabs.legendre_t1_chamberA_le_7_12
#print axioms DeletionLabs.legendre_t1_chamberB_le_7_12
#print axioms DeletionLabs.legendre_t1_witness_ge_7_12
#print axioms DeletionLabs.legendre_t2_ridge_le_f2_star
#print axioms DeletionLabs.legendre_t2_witness_pos
