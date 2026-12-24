import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockHashPublished

/-!
  # OP_HASH160 publication with an empty key, published

  The second occupied slot holds a null vector throughout this
  operation.

  Checked claims:
  * The vector now contains three entries in the initial four-slot array.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied released after ended : State}
  {r : Nat → Word}

/-- The stack end advances from slot two to slot three. The start
and four-slot capacity survive. -/
theorem releaseZeroKeyHeader
    (h : Released signature [] (signatureSlot signature) 0 array fresh copied released after)
    (stack : ItemStack permissions live copied.mem sp array 4 (zeroKeyItems signature)) :
    Core.Output.Header after.mem (sp + 1984#64) array (array + 72#64) (array + 96#64) := by
  have low : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (sp + 56#64) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (array + 48#64 + 8) 8 (sp + 1984#64) 24 :=
    ((stack.apart (held (by decide))).field 48 24 (by decide)).flip.storeField 8 8 (by decide)
  rw [h.mem, Eval.Hash.stackUpdate]
  have before := stack.header.after (out := storeLE 8
    (storeLE 8 copied.mem (array + 48#64 + 8) (fresh + 20)) (sp + 56#64) (array + 48#64))
    (fun i hi => ((spill.field i 8 hi).read_store ..).trans ((slot.field i 8 hi).read_store ..))
  rw [BitVec.add_assoc array 48#64 24, show (48#64 + 24) = 72#64 from rfl]
  exact (before.setFinish _).after fun i hi => (low.field i 8 hi).read_store ..

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
