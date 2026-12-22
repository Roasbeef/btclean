import BtcLean.Impl.ISA.X86.VerifySavedPairInlineReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizeInputs

/-!
  # The signature allocation excludes the entire P2SH backup

  Above the inline bound the real caller requests growth before
  moving any bytes. The concrete allocation supplies the measured
  capacity and remains separate from the optional saved stack.

  Checked claims:
  * The reached malloc request retains its original continuation.
  * All bytes in the external capacity are fresh for both live stacks.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A signature longer than 27 bytes requests the exact growth capacity
after preserving the old size, guard and the original arguments. -/
theorem requestStorage
    (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ atPLT, ResizeEntry signature stub atPLT := by
  have request := call.request
  dsimp only at request
  rw [ite_eq_right (by omega)] at request
  obtain ⟨pc, _, _, obj, amount⟩ := request
  have prior : Scan.Framed y.mem stub.mem (builderSP - 8) 8 := by
    rw [call.mem, cap.mem]
    exact fun _ _ gap => gap.read_store _ _
  have loaded := h.source.after (heap := stub.mem) fun a n ext =>
    prior _ _ (ext.2.storeField 3792 8 (by decide))
  have need := Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).2 large)
    (Spend.signatureTotal limit)
  have count : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  obtain ⟨atPLT, req⟩ := resizeRequest (sp := resizeSP) (loaded.resizeCode size)
    (executable (by decide) (by decide +kernel)) pc call.top
    (writable (by decide) (by decide)) (writable (by decide) (by decide)) amount
    (by omega) need.2.1 count
    (by rw [obj, prior _ _ (separate (by decide) (by decide) (by decide))]; exact h.ready.header.1)
    (by rw [obj]; exact readable (by decide))
    (by rw [call.tls]; exact readable (by decide))
    (by rw [obj]; exact separate (by decide) (by decide) (by decide))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
  have source : Source hash atPLT.mem := loaded.after fun a n ext =>
    req.frame _ _ (ext.2.storeField 3744 48 (by decide))
  obtain ⟨code, slot⟩ := source.malloc size
  have jump := mallocArrives (r := atPLT.regs) (f := atPLT.flags) (fs := atPLT.fsBase)
    code (executable (by decide) (by decide +kernel)) (readable (by decide)) slot (by decide)
  rw [← req.pc] at jump
  refine ⟨atPLT, req, jump, ⟨?_, req.path.direction.trans (bodySavedLink call h cap).1⟩, ?_⟩
  · rw [req.top]; decide
  rw [req.top, req.mem, resizeFrame, Scan.read_eight]
  exact ⟨readable (by decide), rfl, by decide⟩

/-- The full measured signature allocation is fresh even with the
4 KiB P2SH backup interval added to the live set. -/
def SeparateBuffer (array ptr address : Word) (signature key : List UInt8) : Prop :=
  Core.Heap.Fresh (withRegion (signatureLive array ptr address signature key) vector 4096)
    (UserPermit permissions.readable) (UserPermit permissions.writable)
    0 0 signatureBuffer (Spend.signatureCapacity (Script.pushEncoding signature).length)

omit supplied in
/-- The reply to the actual measured request excludes all saved
payloads and headers in addition to the active vectors and reader. -/
theorem separateBuffer (a : KeyHash.Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    SeparateBuffer array ptr address signature key := by
  apply Core.StackItems.extendFresh (a.capacity req large limit)
  have bound := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).2.1
  have gap : DisjointRead vector 4096 signatureBuffer 784 :=
    separate (by decide) (by decide) (by decide)
  exact fun i hi => gap i (lt_of_lt_of_le hi bound)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
