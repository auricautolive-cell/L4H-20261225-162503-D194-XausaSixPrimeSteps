/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
Modified for this proof to retain the needed bit replay and omit unused certificate checks. Original license https://github.com/kim-em/hex-dev/blob/4993d62d0c4ebf4430c26c5186c86d050495cb9c/LICENSE
-/

import Mathlib.Data.Nat.Bits
import XausaAffine


/-!
# Verifying multiplication of an elliptic curve point

An elliptic curve primality certificate needs a finite point `Q` with
`q • Q = O`, where `q` is the smaller prime certified by the next link in
the chain. We calculate this multiple by binary doubling and addition.
Each division uses a supplied modular inverse, checked by multiplication;
the certificate cannot choose a different sequence of scalar bits.

The final size test is the exact integer form of
`q > (n^(1/4) + 1)²`, the strict inequality used with Hasse's bound.
-/

namespace Hex.ECPP

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


end Hex.ECPP
