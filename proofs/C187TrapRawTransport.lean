/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187TrapTupleReadback
public import C187TrapGraphProjection

@[expose] public section


/-! Transport the raw state-coordinate equality to the physical graph. -/

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

theorem oscillatorHilbertEraseTrap_rawState (z : oscillatorHilbertGraph N M ωx ωy) :
    (oscillatorHilbertEraseTrap N M ωx ωy z).val.fst = z.val.fst := by
  change (eraseTrapTuple z.val).fst = z.val.fst
  exact eraseTrapTuple_fst z.val

end C187.PassB


end
