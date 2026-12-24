import BtcLean.Impl.ISA.RV64.DeletionRunning

/-!
  # The head of the RV64 removal loop

  The loop comes back here before each copy of pending bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (scriptChunk scriptChunk_length scriptChunk_get)

/-- The loop head before a copy. -/
structure Head (c : Site) (code pattern : List UInt8) (m : Memory) (pos cut : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos cut out changed
  /-- Execution is at the loop head. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 122
  /-- The current boundary. -/
  posAt : s.regs 5 = word pos
  /-- The start of the pending bytes. -/
  cutAt : s.regs 6 = word cut
  /-- The output capacity. -/
  roomAt : s.regs 7 = word code.length
  /-- The output length. -/
  lenAt : s.regs 8 = word out.length
  /-- The removal flag. -/
  flagAt : s.regs 9 = bit changed
  /-- The output pointer. -/
  dstAt : s.regs 10 = c.dst

end BtcLean.Impl.ISA.RV64.Deletion
