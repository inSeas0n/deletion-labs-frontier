/-
  Negative Soundness Control 1 (MUST FAIL Lean 4.36.0 typechecking):
  Falsely asserts that single-deletion energy `delEnergy` is invariant under
  alternating sign flips `altFlip` (contradicted directly by our Tier 1 theorem
  `DeletionLabs.altFlip_breaks_delEnergy` on `s = [1, 1, -1, -1]`: 1 ≠ 5).
-/

import DeletionLabs

namespace DeletionLabsNegAltFlip

/-- False claim: alternating sign flips preserve `delEnergy` on `[1, 1, -1, -1]`. -/
theorem neg_claim_altflip_preserves_delEnergy :
    DeletionLabs.delEnergy (DeletionLabs.altFlip [1, 1, -1, -1]) =
    DeletionLabs.delEnergy [1, 1, -1, -1] := by
  decide

end DeletionLabsNegAltFlip
