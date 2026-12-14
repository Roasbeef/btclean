import BtcLean.Impl.ISA.X86.VerifyUnlockShaThrough

/-!
  # Live addresses across RIPEMD on x86-64

  The final output is on the heap. Its freshness over the full
  array and each payload matters when the service writes it.

  Checked claims:
  * The checked caller and both replies may use the link and scratch.
  * All checked text and every slot and item survive the framed writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

/-- RIPEMD may use the private stack and saved link, its own
receiver and the heap allocation for the final digest. -/
def RipemdEffects (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead (sp + 1280#64) 96 a n → DisjointRead (reader 20) 20 a n →
    readLE heap a n = readLE m a n

/-- Pushing another method link stays inside the allowed stack range. -/
theorem RipemdEffects.push (effects : RipemdEffects m heap) (link : Word) :
    RipemdEffects m (Btcd.RiscV.storeLE 8 heap (sp - 8) link) := by
  intro a n low ctx dst
  have gap : DisjointRead (sp - 8) 8 a n := low.storeField 4096 8 (by decide)
  exact (gap.read_store _ _).trans (effects _ _ low ctx dst)

/-- A callee's scratch below the pushed link stays inside this range. -/
theorem RipemdEffects.withScratch {out : Memory} (effects : RipemdEffects m heap)
    (frame : Framed heap out (scratchAt (sp - 8)) 4096) :
    RipemdEffects m out := by
  intro a n low ctx dst
  have apart : DisjointRead (scratchAt (sp - 8)) 4096 a n := by
    simpa using low.storeField 0 4096 (by decide)
  exact (frame _ _ apart).trans (effects _ _ low ctx dst)

/-- Every byte outside all three regions is unchanged. -/
theorem RipemdEffects.byte {a : Word} {n i : Nat} (effects : RipemdEffects m heap)
    (low : DisjointRead (scratchAt (sp - 8)) 4104 a n)
    (ctx : DisjointRead (sp + 1280#64) 96 a n)
    (dst : DisjointRead (reader 20) 20 a n) (hi : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := effects _ _ (low.field i 1 hi) (ctx.field i 1 hi) (dst.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The reused pool slot holds twenty writable digest bytes. -/
theorem digestWritable : UserSpan permissions.writable (reader 20) 20 := by
  apply RV64.EngineWitness.interval (by decide)
  intro x lo hi
  exact (access x (le_trans (by decide) lo) (hi.trans_le (by decide))).2

/-- The services preserve nonwritable code, data and loader records. -/
theorem RipemdEffects.keeps (effects : RipemdEffects m heap) :
    Tokenizer.Keeps (fun a => ¬permissions.writable a) m heap := by
  intro a out
  have eq := effects.byte (writableOutside (writable (by decide) (by decide)) out)
    (writableOutside (writable (by decide) (by decide)) out)
    (writableOutside digestWritable out) (i := 0) (by decide)
  simpa [word] using eq

/-- All the method images remain mapped after a framed transfer. -/
theorem RipemdEffects.images (effects : RipemdEffects m heap) (text : HashText m) : HashText heap :=
  text.after fun image exec _ => effects.keeps.mapped
    (exec.mono fun _ h => permissions.protectedCode _ h.2) image

/-- The caller can continue fetching instructions from EvalScript. -/
theorem RipemdEffects.image (effects : RipemdEffects m heap)
    (code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m) :
    Mapped coreAMD64EvalScriptBase coreAMD64EvalScript heap := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  exact effects.keeps.mapped (ex.mono fun _ h => permissions.protectedCode _ h.2) code

/-- The original stack survives even when Finalize writes the digest
because that allocation excludes all occupied slots and their payloads. -/
theorem RipemdEffects.stack (effects : RipemdEffects m heap)
    (before : MainStack permissions live m sp array count items)
    (space : StackCopy.DataAllocation
      (Core.StackItems.withRegion (withItems live items) array (24 * count))
      permissions (reader 20) 20) :
    MainStack permissions live heap sp array count items := by
  obtain ⟨content, owned, storage⟩ := before.storage
  refine ⟨before.nonempty, before.fits, before.header.after ?_, content.after
    (Core.StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, storage⟩
  · intro i hi
    apply effects
    all_goals
      refine DisjointRead.field (base := sp + 1984#64) (n := 24) ?_ i 8 hi
      exact separate (by decide) (by decide) (by decide)
  · have all := Core.StackItems.regionSpan (withItems live items) storage.2.1.1
    intro i n bound
    have room := bound.trans (Nat.mul_le_mul_left 24 before.fits)
    exact effects _ _ ((before.apart (held (by decide))).field i n room)
      ((before.apart (held (by decide))).field i n room)
      ((space.apart all).field i n room)
  intro a n item away
  exact effects _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))
    (space.apart (item.mono fun _ h => .inl h))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
