import BtcLean.Impl.ISA.X86.VerifyUnlockHashRecycle
import BtcLean.Impl.ISA.X86.EvalHashTransfer

/-!
  # The x86-64 digest transfer reaches the linked memmove stub

  The same stack slot that was cleared for the allocation now
  has a limit, a start pointer and zero occupied bytes. The link
  and target are supplied by the interpreter's actual call.

  Checked claims:
  * The temporary digest survives the allocation and stub call.
  * RDI, RSI and RDX supply the two live buffers and size 20.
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

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

/-- The scratch writes leading to memmove affect the 24-byte
slot under construction and the pushed link only. -/
def SlotFrame (array : Word) (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (sp - 8) 8 a n → DisjointRead (array + 48#64) 24 a n →
    readLE heap a n = readLE m a n

/-- The new allocation returns with only the third slot and link changed. -/
theorem Recycled.frame
    (h : Recycled signature key ptr address array fresh returned request alloc) :
    SlotFrame array returned.mem alloc.mem := by
  have clear : Framed returned.mem (StackCopy.cleared returned.mem (array + 48#64))
      (array + 48#64) 24 := by
    unfold StackCopy.cleared
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a n link slot
  rw [h.mem, link.read_store, clear _ _ slot]

/-- A framed transfer to the import still has the local result
available for copying. -/
theorem SlotFrame.digest
    (frame : SlotFrame array m heap)
    (slots : array = headers 4)
    (prior : Core.Output.Holds m (sp + 960#64) (reader 20) (reader 20 + 20)
      (Hash160.hash160 key)) :
    Core.Output.Holds heap (sp + 960#64) (reader 20) (reader 20 + 20)
      (Hash160.hash160 key) := by
  subst array
  refine ⟨prior.1.after ?_, ?_⟩
  · intro i hi
    exact frame _ _ ((show DisjointRead (sp - 8) 8 (sp + 960#64) 24 from
      separate (by decide) (by decide) (by decide)).field i 8 hi)
      ((show DisjointRead (headers 4 + 48#64) 24 (sp + 960#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi)
  intro i hi
  have small := hi.trans_le (Hash160.hash160_length key).le
  have eq := frame _ _ ((show DisjointRead (sp - 8) 8 (reader 20) 20 from
    separate (by decide) (by decide) (by decide)).field i 1 small)
    ((show DisjointRead (headers 4 + 48#64) 24 (reader 20) 20 from
      separate (by decide) (by decide) (by decide)).field i 1 small)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (prior.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The checked memmove invocation has a concrete size, source,
destination, return address and protected interpreter registers. -/
structure AtTransfer (array fresh : Word) (alloc stub : State) : Prop where
  /-- The interpreter reaches the stub on a checked path. -/
  path : CheckedTrace permissions alloc stub
  /-- The reached address is the start of the mapped stub. -/
  pc : stub.pc = 0 + coreAMD64MemmovePLTBase
  /-- The link, alignment, scratch range and direction flag are valid. -/
  entry : LibraryEntry stub (coreAMD64EvalScriptBase + 3032)
  /-- All three arguments match the local digest and actual allocation. -/
  args : stub.regs 7 = fresh ∧ stub.regs 6 = reader 20 ∧ stub.regs 2 = 20
  /-- The caller saves enough information to publish and release. -/
  saved : stub.regs 5 = sp + 1840 ∧ stub.regs 12 = alloc.regs 12 ∧
    stub.regs 3 = array + 48#64 ∧ stub.regs 13 = reader 20 ∧ stub.regs 14 = 20 ∧
    stub.fsBase = 0x6000
  /-- The new header is empty until the copy completes. -/
  mem : stub.mem = storeLE 8 (Eval.Payload.sparePrepared alloc.mem (array + 48#64) fresh 20)
    (sp - 8) (coreAMD64EvalScriptBase + 3032)

/-- The checked caller selects the multi-byte copy from the
current result vector's pointer and end fields. -/
theorem Recycled.transfer
    (h : Recycled signature key ptr address array fresh returned request alloc)
    (base : Removed hash signature key ptr address array fresh call result returned) :
    ∃ stub, AtTransfer array fresh alloc stub := by
  obtain ⟨_, _, _, _, frame, _⟩ := base.control
  obtain ⟨top, bp, _, slot, size, tls, clear⟩ := h.saved
  have code := region_mapped h.image 2969 63
  have exec := region_span frame.exec (by decide +kernel : 2969 + 63 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.transferCode_eq] at code exec
  have digest := (h.frame.digest base.release.slots base.digest).1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  have run := Eval.Hash.transfer (r := alloc.regs) (f := alloc.flags) (fs := alloc.fsBase)
    code exec top bp slot size h.reply.2 digest frame.access
    (base.stack.storage.2.2.2.1.field 48 24 (by decide))
    ((base.stack.apart (held (by decide))).field 48 24 (by decide) |>.flip)
    (writable (by decide) (by decide)) (by decide)
  rw [← show alloc.pc = coreAMD64EvalScriptBase + 2969#64 + 0 from h.link] at run
  obtain ⟨_, t, path, target, seg, rsp, rbp, script, slotAt,
    dst, src, len, addr, n, df, mem⟩ := run
  have direction : t.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  have ret : readLE t.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 3032 := by
    rw [mem]
    exact Scan.read_eight ..
  exact ⟨t, path, target, libraryEntry rsp direction ret (by decide),
    ⟨dst, src, len⟩, ⟨rbp, script, slotAt, addr, n, seg.trans tls⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
