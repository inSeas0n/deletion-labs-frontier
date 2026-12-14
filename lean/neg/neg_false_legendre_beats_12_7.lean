/-
  Negative Soundness Control 3 (MUST FAIL Lean 4.36.0 typechecking):
  Falsely asserts that some cyclic shift `r = 1/4 - d/D` (`d > 0`) beats the exact
  `7/12` inverse-merit floor (`12/7` Rotated Legendre ceiling) at the witness cut
  `tau = 1/4 + d/D`, contradicting `DeletionLabs.legendre_t1_witness_ge_7_12`.
-/

import DeletionLabs

namespace DeletionLabsNegLegendre

/-- False claim: witness cut at `d = 1, D = 8` (`r = 1/8, tau = 3/8`) beats `7/12`. -/
theorem neg_claim_shift_beats_12_7 :
    let d : Int := 1
    let D : Int := 8
    7 * D ^ 3 + 48 * d ^ 2 * D + 128 * d ^ 3 < 7 * D ^ 3 := by
  omega

end DeletionLabsNegLegendre
