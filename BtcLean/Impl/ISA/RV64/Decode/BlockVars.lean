import BtcLean.Impl.ISA.RV64.Decode.BlockFrame

/-!
  # The variables of the loop in btcd's block reader

  Checked claims:

  * `BlockVars.same`: calls and stores to other places keep the variables.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go

/-- The frame has the number `n` of transactions, the script buffer `a`, and the variables of the
function that returns this script buffer. -/
structure BlockVars (r : Nat → Word) (a : Word) (n : Nat) (heap : Memory) : Prop where
  /-- The number of transactions. -/
  count : readLE heap (r 2 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n
  /-- The script buffer. -/
  arena : readLE heap (r 2 + 18446744073709551472#64) 8 = a
  /-- The function that returns the script buffer. -/
  release : readLE heap (r 2 + 18446744073709551480#64) 8 = btcdRV64BlockDecodeReleaseBase
  /-- Its script buffer. -/
  held : readLE heap (r 2 + 18446744073709551488#64) 8 = a
  /-- The address of these variables. -/
  vars : readLE heap (r 2 + 18446744073709551608#64) 8 = r 2 + 18446744073709551480#64

variable {r : Nat → Word} {a : Word} {n : Nat} {m heap : Memory}

/-- Calls and stores to other places keep the variables. -/
theorem BlockVars.same (h : BlockVars r a n m)
    (one : Same (r 2 + 18446744073709551408#64, 8) m heap)
    (two : Same (r 2 + 18446744073709551472#64, 24) m heap)
    (three : Same (r 2 + 18446744073709551608#64, 8) m heap) : BlockVars r a n heap where
  count := (one.read (by region)).trans h.count
  arena := (two.read (by region)).trans h.arena
  release := (two.read (by region)).trans h.release
  held := (two.read (by region)).trans h.held
  vars := (three.read (by region)).trans h.vars

end BtcLean.Impl.ISA.RV64.Decode
