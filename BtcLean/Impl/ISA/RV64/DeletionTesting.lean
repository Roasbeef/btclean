import BtcLean.Impl.ISA.RV64.DeletionHead

/-!
  # The occurrence test of the RV64 removal loop

  The loop tests for an occurrence of the pattern at an opcode boundary, when
  no copied byte is pending.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (scriptChunk scriptChunk_length scriptChunk_get)

/-- The occurrence test at an opcode boundary, with no bytes pending. -/
structure Testing (c : Site) (code pattern : List UInt8) (m : Memory) (pos : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos pos out changed
  /-- Execution is at the test. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 230
  /-- The pattern length. -/
  widthAt : s.regs 5 = word pattern.length
  /-- The script length. -/
  sizeAt : s.regs 6 = word code.length
  /-- The current boundary. -/
  posAt : s.regs 7 = word pos
  /-- The removal flag. -/
  flagAt : s.regs 8 = bit changed
  /-- The saved output header. -/
  header : Header c.sp c.dst code.length out.length s.mem

end BtcLean.Impl.ISA.RV64.Deletion
