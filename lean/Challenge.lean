import DeletionLabsUmbrella

/-!
# The Theorems of Deletion-LABS Frontier, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.36.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` or `Iff.rfl` how every predicate and function
  used by the 26 headline theorems unfolds into primitive Lean `Init` types (`List`, `Int`, `Nat`).
- Each theorem `example` restates all 26 headline paper theorems (Table 1 of
  `paper/deletion_labs.tex`: `Z_2 x Z_2` invariance, Cross-Cut Lag-Shift Decompositions for
  `t = 1, 2` & alternating-flip symmetry break, Universal Cross-Cut Parseval Identity,
  generalized `t`-deletion mod-4 parity, Multi-Deletion Mertens pruning soundness, GPU
  Gray/endpoint update identities, and exact integer / `Z[sqrt(71)]` Rotated Legendre `t = 1, 2`
  certificates) with their full un-abbreviated types.
- `lean/DeletionLabs.lean` is kept 100% unmutated; `lean/DeletionLabsUmbrella.lean` re-exports
  `DeletionLabs` and supplies constructive (`0 Classical.choice`) proofs under
  `DeletionLabs.Constructive.*` for the 6 theorems whose original `DeletionLabs.lean` proofs
  invoked `grind` or classical `simp`.
- Every `#guard_msgs` block fails the build unless every audited theorem depends strictly on a
  subset of `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open DeletionLabs

namespace DeletionLabs.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (s : List Int) :
    IsPM1 s ↔ ∀ x ∈ s, x = 1 ∨ x = -1 := Iff.rfl

example (p : Nat) : deleteAt [] p = [] := rfl
example (x : Int) (xs : List Int) : deleteAt (x :: xs) 0 = xs := rfl
example (x : Int) (xs : List Int) (p : Nat) :
    deleteAt (x :: xs) (p + 1) = x :: deleteAt xs p := rfl

example (s : List Int) : negSeq s = s.map (fun x => -x) := rfl

example (s : List Int) : altFlip s = altFlipAux 0 s := rfl

example (i : Nat) : altSign i = if i % 2 = 0 then 1 else -1 := rfl

example (b : List Int) (k : Nat) :
    autocorr b k = (b.zip (b.drop k)).foldl (fun acc p => acc + p.1 * p.2) 0 := rfl

example (b : List Int) :
    energy b =
      ((List.range b.length).drop 1).foldl (fun acc k => acc + (autocorr b k) * (autocorr b k)) 0 :=
  rfl

example (s : List Int) :
    delEnergy s =
      (List.range s.length).foldl (fun acc p => max acc (energy (deleteAt s p))) 0 := rfl

example (K : Int) (u : Nat) :
    mertensLagLB K u =
      let aK := K.natAbs
      if aK > u then (aK - u : Int) else ((K + (u : Int)) % 2) := rfl

example (a b : List Int) (k : Nat) :
    crossPairs a b k = (a.drop (a.length - k)).zip (b.drop (k - a.length)) := rfl

example (a b : List Int) (k : Nat) :
    crossCorr a b k = (crossPairs a b k).foldl (fun acc p => acc + p.1 * p.2) 0 := rfl

example (j : Nat) : flipAt [] j = [] := rfl
example (x : Int) (xs : List Int) : flipAt (x :: xs) 0 = (-x) :: xs := rfl
example (x : Int) (xs : List Int) (j : Nat) :
    flipAt (x :: xs) (j + 1) = x :: flipAt xs j := rfl

example (s : List Int) : deleteSubseqs 0 s = [s] := by cases s <;> rfl
example (t : Nat) : deleteSubseqs (t + 1) [] = [] := rfl
example (t : Nat) (x : Int) (xs : List Int) :
    deleteSubseqs (t + 1) (x :: xs) =
      deleteSubseqs t xs ++ (deleteSubseqs (t + 1) xs).map (x :: ·) := rfl

example (t : Nat) (s : List Int) :
    delEnergyT t s = (deleteSubseqs t s).foldl (fun acc b => max acc (energy b)) 0 := rfl

example (L R : List Int) :
    crossEnergy L R =
      ((List.range (L.length + R.length)).drop 1).foldl
        (fun acc k => acc + crossCorr L R k * crossCorr L R k) 0 := rfl

example (L R : List Int) (M : Nat) :
    autocorrInner L R M =
      ((List.range M).drop 1).foldl (fun acc k => acc + autocorr L k * autocorr R k) 0 := rfl

example (a c : List Int) (g k : Nat) :
    crossPairsGap a c g k = (a.drop (a.length + g - k)).zip (c.drop (k - (a.length + g))) := rfl

example (a c : List Int) (g k : Nat) :
    crossCorrGap a c g k = (crossPairsGap a c g k).foldl (fun acc p => acc + p.1 * p.2) 0 := rfl

example (x y : Q71) :
    Q71.mul x y = ⟨x.a * y.a + 71 * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

example (x : Q71) : Q71.sq x = Q71.mul x x := rfl

example (x : Q71) :
    Q71.Nonneg x ↔
      (0 ≤ x.a ∧ 0 ≤ x.b) ∨
      (0 ≤ x.a ∧ x.b < 0 ∧ 71 * x.b ^ 2 ≤ x.a ^ 2) ∨
      (x.a < 0 ∧ 0 ≤ x.b ∧ x.a ^ 2 ≤ 71 * x.b ^ 2) := Iff.rfl

example (x : Q71) :
    Q71.Pos x ↔
      (0 < x.a ∧ 0 ≤ x.b) ∨
      (0 ≤ x.a ∧ 0 < x.b) ∨
      (0 ≤ x.a ∧ x.b < 0 ∧ 71 * x.b ^ 2 < x.a ^ 2) ∨
      (x.a < 0 ∧ 0 < x.b ∧ x.a ^ 2 < 71 * x.b ^ 2) := Iff.rfl

/-! ## Category 1: Z_2 x Z_2 & Classic LABS Symmetry Invariance -/

example (s : List Int) : delEnergy (negSeq s) = delEnergy s :=
  delEnergy_neg s

example (s : List Int) : delEnergy s.reverse = delEnergy s :=
  delEnergy_reverse s

example (b : List Int) : energy (altFlip b) = energy b :=
  energy_altFlip b

/-! ## Category 2: Cross-Cut Lag-Shift Decompositions & Alternating-Flip Symmetry Break -/

example (s : List Int) (p k : Nat) :
    autocorr (deleteAt s p) k =
      autocorr (s.take p) k + crossCorr (s.take p) (s.drop (p + 1)) k +
      autocorr (s.drop (p + 1)) k :=
  autocorr_deleteAt_decomp s p k

example (s : List Int) (p k : Nat) (hp : p ≤ s.length) :
    autocorr (deleteAt (altFlip s) p) k =
      altSign k * (autocorr (s.take p) k + autocorr (s.drop (p + 1)) k -
                   crossCorr (s.take p) (s.drop (p + 1)) k) :=
  autocorr_deleteAt_altFlip s p k hp

example (a b c : List Int) (k : Nat) :
    autocorr (a ++ b ++ c) k =
      autocorr a k + autocorr b k + autocorr c k +
      crossCorr a b k + crossCorr b c k + crossCorrGap a c b.length k :=
  autocorr_three_block_decomp a b c k

example :
    ∃ s : List Int, IsPM1 s ∧
      energy (altFlip s) = energy s ∧
      delEnergy (altFlip s) ≠ delEnergy s :=
  altFlip_breaks_delEnergy

/-! ## Category 3: Universal Cross-Cut Parseval Identity -/

example (L R : List Int) (hL : IsPM1 L) (hR : IsPM1 R) :
    crossEnergy L R =
      (L.length : Int) * (R.length : Int) + 2 * autocorrInner L R (L.length + R.length) :=
  crossCorr_sq_sum_eq_parseval L R hL hR

/-! ## Category 4: Exact Mod-4 Parity Invariant (`t = 1`) -/

example (s : List Int) (hs : IsPM1 s) (hne : 0 < s.length) :
    (delEnergy s) % 4 = (((s.length - 1) / 2 : Nat) : Int) % 4 :=
  delEnergy_mod4 s hs hne

example (s : List Int) (hs : IsPM1 s) (hne : 0 < s.length)
    (U : Int) (hU : U % 4 = (((s.length - 1) / 2 : Nat) : Int) % 4)
    (hlt : delEnergy s < U) :
    delEnergy s ≤ U - 4 :=
  strict_beat_drops_by_4 s hs hne U hU hlt

/-! ## Category 5: Exact GPU Kernel Bridge Identities (Endpoint Shift & Gray-Code Flip) -/

example (s : List Int) (k : Nat) (hk1 : 1 ≤ k) (hkn : k < s.length - 1) :
    autocorr (deleteAt s (s.length - 1)) k =
      autocorr (deleteAt s 0) k + s[0]'(by omega) * s[k]'(by omega) -
      s[s.length - 1 - k]'(by omega) * s[s.length - 1]'(by omega) :=
  autocorr_delete_last_eq_delete_first_shift s k hk1 hkn

example (b : List Int) (j k : Nat) (hj : j < b.length) (hk1 : 1 ≤ k) :
    autocorr (flipAt b j) k =
      autocorr b k + 2 * (-(b[j]'hj) *
        ((if hL : k ≤ j then b[j - k]'(by omega) else 0) +
         (if hR : j + k < b.length then b[j + k]'hR else 0))) :=
  autocorr_flipAt b j k hj hk1

example (c d : Int) :
    (c + 2 * d) * (c + 2 * d) - c * c = 4 * d * (c + d) :=
  gray_sq_delta c d

/-! ## Category 6: Multi-Deletion Mertens Pruning Soundness -/

example (K X : Int) (u : Nat)
    (hbound : -(u : Int) ≤ X ∧ X ≤ (u : Int))
    (hpar : X % 2 = (u : Int) % 2) :
    (mertensLagLB K u) * (mertensLagLB K u) ≤ (K + X) * (K + X) :=
  mertens_lag_lb_sound K X u hbound hpar

example (b : List Int) (K : Nat → Int) (u : Nat → Nat)
    (hvalid : ∀ k ∈ (List.range b.length).drop 1,
      -(u k : Int) ≤ autocorr b k - K k ∧
      autocorr b k - K k ≤ (u k : Int) ∧
      (autocorr b k - K k) % 2 = (u k : Int) % 2) :
    ((List.range b.length).drop 1).foldl
      (fun acc k => acc + mertensLagLB (K k) (u k) * mertensLagLB (K k) (u k)) 0 ≤ energy b :=
  mertens_sum_lb_sound b K u hvalid

example (s : List Int) (B : Int)
    (p : Nat) (hp : p < s.length) (LB : Int)
    (hlb : LB ≤ energy (deleteAt s p)) (hgt : B < LB) :
    B < delEnergy s :=
  multi_del_prune_sound s B p hp LB hlb hgt

/-! ## Category 7: Generalized `t`-Deletion Symmetry, Mod-4 Parity & `t = 2` Break -/

example (t : Nat) (s : List Int) :
    delEnergyT t (negSeq s) = delEnergyT t s :=
  delEnergyT_neg t s

example (t : Nat) (s : List Int) :
    delEnergyT t s.reverse = delEnergyT t s :=
  Constructive.delEnergyT_reverse t s

example (t : Nat) (s : List Int) (hs : IsPM1 s) (ht : t ≤ s.length) :
    (delEnergyT t s) % 4 = (((s.length - t) / 2 : Nat) : Int) % 4 :=
  delEnergyT_mod4 t s hs ht

example (t : Nat) (s : List Int) (hs : IsPM1 s) (ht : t ≤ s.length)
    (U : Int) (hU : U % 4 = (((s.length - t) / 2 : Nat) : Int) % 4)
    (hlt : delEnergyT t s < U) :
    delEnergyT t s ≤ U - 4 :=
  delEnergyT_strict_beat_drops_by_4 t s hs ht U hU hlt

example :
    ∃ s : List Int, IsPM1 s ∧
      energy (altFlip s) = energy s ∧
      delEnergyT 2 (altFlip s) ≠ delEnergyT 2 s :=
  altFlip_breaks_delEnergyT2

/-! ## Category 8: Exact Algebraic Certificates for `t = 1` (`12/7`) & `t = 2` (`ℤ[√71]`) Rotated Legendre Ceilings -/

example (t D : Int) (ht : 0 ≤ t) (h4t : 4 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D + 24 * t * D ^ 2 + 2 * D ^ 3 ≤ 7 * D ^ 3 :=
  Constructive.legendre_t1_chamberA_le_7_12 t D ht h4t hD

example (t D : Int) (hlo : D ≤ 4 * t) (hhi : 2 * t ≤ D) (hD : 0 < D) :
    128 * t ^ 3 - 48 * t ^ 2 * D - 24 * t * D ^ 2 + 14 * D ^ 3 ≤ 7 * D ^ 3 :=
  Constructive.legendre_t1_chamberB_le_7_12 t D hlo hhi hD

example (d D : Int) (hd : 0 ≤ d) (hD : 0 < D) :
    7 * D ^ 3 ≤ 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3 ∧
    (0 < d → 7 * D ^ 3 < 7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3) :=
  Constructive.legendre_t1_witness_ge_7_12 d D hd hD

example (h D : Int) (h12 : 12 * h ≤ D) (hD : 0 < D) :
    Q71.Nonneg ⟨
      54388 * D ^ 3 - (10648000 * h ^ 3 - 3775200 * h ^ 2 * D + 399300 * h * D ^ 2 + 42350 * D ^ 3),
      142 * D ^ 3
    ⟩ :=
  Constructive.legendre_t2_ridge_le_f2_star h D h12 hD

example (d D : Int) (hd : 0 < d) (hD : 0 < D) :
    Q71.Pos ⟨
      (-1536) * d * D ^ 2 + 221760 * d ^ 2 * D + 774400 * d ^ 3,
      1176 * d * D ^ 2 + 2640 * d ^ 2 * D
    ⟩ :=
  Constructive.legendre_t2_witness_pos d D hd hD

/-! ## Strict Constructive Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`) -/

/-- info: 'DeletionLabs.delEnergy_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergy_neg

/-- info: 'DeletionLabs.delEnergy_reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergy_reverse

/-- info: 'DeletionLabs.energy_altFlip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.energy_altFlip

/-- info: 'DeletionLabs.autocorr_deleteAt_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.autocorr_deleteAt_decomp

/-- info: 'DeletionLabs.autocorr_deleteAt_altFlip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.autocorr_deleteAt_altFlip

/-- info: 'DeletionLabs.autocorr_three_block_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.autocorr_three_block_decomp

/-- info: 'DeletionLabs.altFlip_breaks_delEnergy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.altFlip_breaks_delEnergy

/-- info: 'DeletionLabs.crossCorr_sq_sum_eq_parseval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.crossCorr_sq_sum_eq_parseval

/-- info: 'DeletionLabs.delEnergy_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergy_mod4

/-- info: 'DeletionLabs.strict_beat_drops_by_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.strict_beat_drops_by_4

/-- info: 'DeletionLabs.autocorr_delete_last_eq_delete_first_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.autocorr_delete_last_eq_delete_first_shift

/-- info: 'DeletionLabs.autocorr_flipAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.autocorr_flipAt

/-- info: 'DeletionLabs.gray_sq_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.gray_sq_delta

/-- info: 'DeletionLabs.mertens_lag_lb_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.mertens_lag_lb_sound

/-- info: 'DeletionLabs.mertens_sum_lb_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.mertens_sum_lb_sound

/-- info: 'DeletionLabs.multi_del_prune_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.multi_del_prune_sound

/-- info: 'DeletionLabs.delEnergyT_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergyT_neg

/-- info: 'DeletionLabs.Constructive.delEnergyT_reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.delEnergyT_reverse

/-- info: 'DeletionLabs.delEnergyT_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergyT_mod4

/-- info: 'DeletionLabs.delEnergyT_strict_beat_drops_by_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.delEnergyT_strict_beat_drops_by_4

/-- info: 'DeletionLabs.altFlip_breaks_delEnergyT2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.altFlip_breaks_delEnergyT2

/-- info: 'DeletionLabs.Constructive.legendre_t1_chamberA_le_7_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.legendre_t1_chamberA_le_7_12

/-- info: 'DeletionLabs.Constructive.legendre_t1_chamberB_le_7_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.legendre_t1_chamberB_le_7_12

/-- info: 'DeletionLabs.Constructive.legendre_t1_witness_ge_7_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.legendre_t1_witness_ge_7_12

/-- info: 'DeletionLabs.Constructive.legendre_t2_ridge_le_f2_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.legendre_t2_ridge_le_f2_star

/-- info: 'DeletionLabs.Constructive.legendre_t2_witness_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionLabs.Constructive.legendre_t2_witness_pos

end DeletionLabs.Challenge
