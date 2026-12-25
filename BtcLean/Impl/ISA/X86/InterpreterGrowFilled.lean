import BtcLean.Impl.ISA.X86.InterpreterGrowCall

/-!
  # The new stack element has its contents

  At +280 both ways of copying have come together. The new element is
  complete except for the end of its contents. The old headers are still
  in the old block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions}

/-- The state at +280. The new outer block is at `array` and the contents
of the new element are at `a`. -/
structure GrowFilled (H : Heap (Data p)) (S : Word × Nat) (base start : Memory) (fs sp : Word)
    (g : Nat → Word) (guard back vec out : Word) (cap : Nat) (rows : List StackRow)
    (bytes : List UInt8) (mine : List (Word × Nat)) (k : Nat) (array a : Word) (v : State) :
    Prop where
  /-- The registers. -/
  site : CallSite sp fs (growing out vec (array + word (24 * rows.length)) array rows.length)
    (growEntry + 280) v
  /-- RCX: the contents. -/
  block : v.regs 1 = a
  /-- RDX: the length. -/
  size : v.regs 2 = word bytes.length
  /-- The storage in use. -/
  work : HeapWork H S base v.mem (scriptBlocks a bytes.length ++
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) k
  /-- The bound on the changes. -/
  trail : HeapTrail H [growRange sp] start v.mem
    (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)])
  /-- The new capacity. -/
  room : readLE v.mem (sp + 16#64) 8 = word (grown rows.length)
  /-- The saved words. -/
  saved : Slots v.mem sp (growSaved g guard back)
  /-- The start in the new header. -/
  first : readLE v.mem (array + word (24 * rows.length)) 8 = a
  /-- The end of the block in the new header. -/
  stop : readLE v.mem (array + word (24 * rows.length) + 16#64) 8 = a + word bytes.length
  /-- The contents. -/
  data : ShaReply.argument v.mem a (word bytes.length) = bytes
  /-- Only an empty element has no block. -/
  null : bytes.length = 0 ↔ a = 0
  /-- The outer block is not null. -/
  some : array ≠ 0

end BtcLean.Impl.ISA.X86.Interpreter
