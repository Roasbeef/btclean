import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Stage
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Wish
import BtcLean.Impl.ISA.X86.Chain.LegacySigOps

/-!
  # The type `Adding`

  This type belongs to `Counts.lean`:
  the signature operations in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open Wide

/-- The state in the loop over the counts. The next pointer is `a` and the sum so far
is `n`. -/
structure Adding (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (a last : Word) (n : Nat) (u : Nat → Word) (heap : Memory) :
    Prop extends Stage p H fs c r m u heap, Wish r u where
  /-- The block. -/
  u3 : u 3 = r 7
  /-- The next pointer. -/
  u15 : u 15 = a
  /-- The sum. -/
  u14 : u 14 = zx (word n)
  /-- The end of the pointers. -/
  last : readLE heap (r 4 - 336#64) 8 = last
  /-- The place of the message. -/
  state : readLE heap (r 4 - 344#64) 8 = r 4 - 136#64

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
