import BtcLean.Impl.ISA.RV64.DeletionLocals
import BtcLean.Impl.ISA.RV64.ExecutePatternMove
import BtcLean.Impl.ISA.RV64.GoMove

/-!
  # The facts that hold everywhere in the RV64 removal loop

  Only the writable ranges change, the frame stays current, and the output
  buffer holds the bytes that the loop kept so far.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (scriptChunk scriptChunk_length scriptChunk_get)

/-- The output buffer starts with these bytes. -/
def Stored (dst : Word) (out : List UInt8) (m : Memory) : Prop :=
  ∀ i (hi : i < out.length), m (dst + word i) = out[i].toBitVec

/-- What holds at every place of the loop: only the writable ranges changed
since the start `m`, the frame is current and the output is stored. -/
structure Running (c : Site) (size : Nat) (out : List UInt8) (m : Memory) (s : State) :
    Prop where
  /-- Only the ranges of the loop changed. -/
  writes : Changes (c.writes size) m s.mem
  /-- The stack pointer is the frame base. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : s.regs 27 = c.thread
  /-- The buffer holds the output so far. -/
  stored : Stored c.dst out s.mem

end BtcLean.Impl.ISA.RV64.Deletion
