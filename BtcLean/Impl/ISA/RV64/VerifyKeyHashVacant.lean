import BtcLean.Impl.ISA.RV64.VerifyKeyHashTransfer

/-!
  # The vacant header and the local HASH160 vector

  Clearing and reserving the third slot leave its neighbors
  and the source vector alone. The header write at the pop is
  separate from all three slots.

  Checked claims:
  * The stores to the open slot fit its twenty-four bytes.
  * The local vector and the memmove binding survive the preparation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

/-- Only the end pointer of the stack changes during the pop. -/
theorem poppedFrame : Framed m (popped m array) (sp + 64) 8 :=
  fun _ _ gap => gap.read_store ..

/-- The three zero stores stay inside the retired header. -/
theorem clearedFrame : Framed m (cleared m (headers 4)) (headers 4 + 48) 24 := by
  intro a n gap
  unfold cleared
  erw [(gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store, (gap.storeField 8 8 (by decide)).read_store]

/-- The stores installing the new allocation touch the same header. -/
theorem reservedFrame : Framed m (reserved m) (headers 4 + 48) 24 := by
  intro a n gap
  unfold reserved
  erw [(gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 8 8 (by decide)).read_store, (gap.storeField 0 8 (by decide)).read_store]

/-- The source header still describes the complete local digest
when operator new returns its destination. -/
theorem Allocated.source (run : Allocated ptr address array fresh signature key out b)
    (done : Hashed signature key ptr address array fresh out) :
    Core.Output.Header b.mem (child sp + 816) (reader 20)
      (reader 20 + 20) (reader 20 + 20) := by
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  have gap : DisjointRead (sp + 64) 8 (child sp + 816) 24 := away (by decide)
  have dst : DisjointRead (headers 4 + 48) 24 (child sp + 816) 24 := away (by decide)
  apply done.2.2.1.1.after
  intro i hi
  exact (clearedFrame _ _ (dst.field i 8 hi)).trans (poppedFrame _ _ (gap.field i 8 hi))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The resolved memmove stub and its slot are outside the
stack end and the six stores to the newly reserved header. -/
theorem Allocated.moveFrom (run : Allocated ptr address array fresh signature key out b)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 (reserved b.mem) := by
  obtain ⟨mapped, ex, rd, link, bit⟩ := origin.move size
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  have gap : DisjointRead (headers 4 + 48) 24 (0 + coreRV64MemmovePLTBase)
      coreRV64MemmovePLT.size := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (0 + coreRV64MemmoveSlot) 8 := away (by decide)
  refine ⟨reservedFrame.mapped gap (clearedFrame.mapped gap
    (poppedFrame.mapped (away (by decide)) mapped)), ex, rd, ?_, bit⟩
  rw [reservedFrame _ _ slot, clearedFrame _ _ slot, poppedFrame _ _ (away (by decide))]
  exact link

/-- The original caller still has the resolved transfer after allocation. -/
theorem Allocated.move (run : Allocated ptr address array fresh signature key out b)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 (reserved b.mem) :=
  run.moveFrom origin.history size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
