import BtcLean.Impl.ISA.X86.VerifyZeroKeyCommitmentPath
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualLoop

/-!
  # Advancing to OP_EQUALVERIFY over the empty-key stack

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * All four slots and the pending reader reach the comparison instruction.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The depth check continued to the reader with the two remaining
opcodes and an allocated buffer already available. -/
structure ZeroKeyEqualLoop (hash : List UInt8) (array : Word) (items : Items)
    (checked next : State) : Prop where
  /-- The position advanced once while the cursor stayed fixed. -/
  path : ZeroKeyLooped hash (data + 23) checked next
  /-- All four occupied slots remain live. -/
  stack : ItemStack permissions live next.mem sp array 4 items
  /-- The reader is still full. -/
  header : Core.Output.Header next.mem (sp + 288#64) (reader 20)
    (reader 20 + 20) (reader 20 + 20)
  /-- The reader and stack allocations remain separate. -/
  space : DataAllocation (Eval.Payload.Sequence.occupied live array 4 items) permissions (reader
    20) 20
  /-- The original opcode bytes remain in place. -/
  rest : Core.ScriptRange next.mem (data + 23) (data + 25) [136, 172]
  /-- The allocator metadata still accounts for all four slots. -/
  supply : Supply next.mem 4

/-- The checked +723 back edge retains the position update, the
full main stack and the existing reader for OP_EQUALVERIFY. -/
theorem ZeroKeyLiteralPlaced.advance
    (step : ZeroKeyLiteralPlaced hash array items loop ready placed checked)
    (size : hash.length = 20) :
    ∃ next, ZeroKeyEqualLoop hash array (items ++ [(Core.SequencePool.payload 3, hash)]) checked
      next := by
  obtain ⟨next, path⟩ := step.frame.advance step.pc step.tls step.regs step.active step.iter
    (by decide)
  refine ⟨next, path, path.stack step.stack, ?_, step.space, ?_, step.supply.path path.path⟩
  · have head := step.buffer.1
    rw [size, show word 20 = 20 from rfl] at head
    rw [path.mem]
    have gap : DisjointRead (sp + 108#64) 4 (sp + 288#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact head.after fun i hi => (gap.field i 8 hi).read_store _ _
  rw [path.mem]
  have gap : DisjointRead (sp + 108#64) 4 (data + 23) 2 :=
    separate (by decide) (by decide) (by decide)
  apply step.rest.after
  intro i hi
  have eq := (gap.field i 1 hi).read_store checked.mem
    (readLE checked.mem (sp + 108#64) 4 + 1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [Eval.increment, word, BitVec.zeroExtend, BitVec.truncate] using
    congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
