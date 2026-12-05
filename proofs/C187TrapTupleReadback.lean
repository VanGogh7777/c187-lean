/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section


/-! Trap erasure on raw tuples, before introducing the physical L² instances. -/

namespace C187.PassB

variable {S D : Type*} [Zero S]

def eraseTrapTuple (z : WithLp 2 (S × WithLp 2 (D × S))) :
    WithLp 2 (S × WithLp 2 (D × S)) :=
  WithLp.toLp 2 (z.fst, WithLp.toLp 2 (z.snd.fst, 0))

theorem eraseTrapTuple_fst (z : WithLp 2 (S × WithLp 2 (D × S))) :
    (eraseTrapTuple z).fst = z.fst := rfl

end C187.PassB

end
