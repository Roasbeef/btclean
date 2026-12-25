import BtcLean.Impl.ISA.RV64.CoreEvalInsertCode

/-!
  # The state after the new element was built on RV64

  The new element is complete except for the end of its contents. The old
  headers are still in the old block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open X86 (Slots)

variable {p : Permissions}

/-- The new outer block is at `array`, and the contents of the new element
are at `a`. -/
structure InsertFilled (H : Heap (Data p)) (P : InsertPlan) (S : Word × Nat) (base start : Memory)
    (sp : Word) (n i : Nat) (bytes : List UInt8) (mine : List (Word × Nat)) (k : Nat)
    (array a : Word) (v : State) : Prop where
  /-- The registers. -/
  site : CallSite sp (P.filledRegs array a) P.filled v
  /-- The storage in use. -/
  work : HeapWork H S base v.mem (scriptBlocks a bytes.length ++ (array, 24 * grown n) :: mine) k
  /-- The bound on the changes. -/
  trail : HeapTrail H [growRange sp] start v.mem
    (scriptBlocks a bytes.length ++ [(array, 24 * grown n)])
  /-- The saved words. -/
  saved : Slots v.mem sp P.vals
  /-- The start in the new header. -/
  first : readLE v.mem (array + word (24 * i)) 8 = a
  /-- The end of the block in the new header. -/
  stop : readLE v.mem (array + word (24 * i) + 16#64) 8 = a + word bytes.length
  /-- The contents. -/
  data : ShaReply.argument v.mem a (word bytes.length) = bytes
  /-- Only an empty element has no block. -/
  null : bytes.length = 0 ↔ a = 0
  /-- The outer block is not null. -/
  some : array ≠ 0
  /-- It is aligned. -/
  even : array.toNat % 8 = 0

end BtcLean.Impl.ISA.RV64.CoreEval
