/-
  Negative Soundness Control 2 (MUST FAIL Lean 4.36.0 typechecking):
  Falsely asserts that an even energy drop of 2 (`E = 392`) satisfies the exact
  mod-4 parity invariant for `n = 46` (`⌊(46 - 1) / 2⌋ % 4 = 22 % 4 = 2`, whereas `392 % 4 = 0`).
-/

namespace DeletionLabsNegMod4

/-- False claim: `E = 392` satisfies the `n = 46` Deletion-LABS mod-4 parity congruence. -/
theorem neg_claim_invalid_mod4_energy_n46 :
    (392 : Int) % 4 = (((46 - 1) / 2 : Nat) : Int) % 4 := by
  omega

end DeletionLabsNegMod4
