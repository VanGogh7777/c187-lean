/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187TrapRawTransport

@[expose] public section


/-! The physical state is unchanged when the trap coordinate is erased. -/

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

theorem oscillatorHilbertEraseTrap_state (z : oscillatorHilbertGraph N M ωx ωy) :
    oscillatorHilbertState N M 0 0 (oscillatorHilbertEraseTrap N M ωx ωy z) =
      oscillatorHilbertState N M ωx ωy z := by
  simpa only [oscillatorHilbertState_apply] using oscillatorHilbertEraseTrap_rawState z

end C187.PassB


end
