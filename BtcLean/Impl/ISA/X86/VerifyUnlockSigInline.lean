import BtcLean.Impl.ISA.X86.VerifyUnlockSigWriter

/-!
  # Appending the entire signature to the direct header

  The one-byte marker lies at the start of the local script object.
  The signature occupies the following bytes up to the four-byte
  count field. The original signature remains in its own allocation.

  Checked claims:
  * The empty shift leaves the header and the source intact.
  * The actual count and byte loop leave the independent push in place.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- The builder has written the entire canonical push. The linked
path still has the original stack, thread and script registers. -/
structure AtPayloadEnd (signature : List UInt8) (data : Word) (back done : State) : Prop where
  /-- The checked count and byte loop lead to the epilogue. -/
  path : CheckedTrace permissions back done
  /-- Control is at the first epilogue instruction. -/
  pc : done.pc = coreAMD64BuildSignatureScriptBase + 194
  /-- The builder frame and guard base are available for the epilogue. -/
  frame : done.regs 4 = builderSP ∧ done.fsBase = 0x6000
  /-- RBX retains the address to return to EvalChecksig. -/
  object : done.regs 3 = pushObject
  /-- The direction flag is still clear. -/
  direction : done.directionFlag = false
  /-- The prevector describes the actual encoded bytes. -/
  storage : Core.Storage done.mem pushObject data (Script.pushEncoding signature).length
  /-- The entire encoding occupies the vector's selected storage. -/
  bytes : Core.ScriptRange done.mem data (data + word (Script.pushEncoding signature).length)
    (Script.pushEncoding signature)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The direct branch writes the full signature push inside the
local script object and keeps every other read outside the link. -/
theorem DirectShift.fill
    (shift : DirectShift signature stub back)
    (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x)
    (nonempty : 0 < signature.length) (short : signature.length ≤ 27) :
    ∃ done, AtPayloadEnd signature pushObject back done ∧ HeaderReads y.mem done.mem := by
  have writer := shift.writer call short
  have limit : signature.length ≤ 520 := by omega
  have width : (Spend.signatureHeader signature).length = 1 := by
    rw [Spend.signatureHeader_length limit, ite_eq_left (by omega)]
  have total : (Script.pushEncoding signature).length = 1 + signature.length := by
    rw [Spend.signaturePush limit, List.length_append, width]
  have fit : pushObject.toNat + (Script.pushEncoding signature).length < 2 ^ 64 := by
    rw [total]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : 1 + signature.length ≤ 28) _)
      (by decide)
  have frame : Scan.Framed y.mem back.mem (builderSP - 8) 8 := by
    intro a n gap
    rw [shift.mem, call.mem, gap.read_store, cap.mem]
  obtain ⟨read, input, away⟩ := h.input limit
  have gap := away (builderSP - 8) 8 (held (by decide))
  have source := input.after (fun _ hit => frame.byte gap hit)
  have marker : HeaderBytes back.mem signature := by
    obtain ⟨stored, head⟩ := h.ready.header
    refine ⟨(frame _ _ (separate (by decide) (by decide) (by decide))).trans stored,
      head.after ?_⟩
    intro i hi
    rw [width] at hi
    exact frame.byte (separate (by decide) (by decide) (by decide)) hi
  have code := Eval.preserve (cap.trace.trans call.trace) h.image h.marker.start.start.exec
  rw [← shift.mem] at code
  have dst : back.regs 5 = pushObject + 1 := by rw [writer.target.2, width]; rfl
  have writableScript : UserSpan permissions.writable pushObject 32 :=
    writable (by decide) (by decide)
  have liveSlot := away pushObject 32 (held (by decide))
  have field : DisjointRead (pushObject + 1) 27 (pushObject + 28) 4 :=
    DisjointRead.atOffsets _ (by decide)
  obtain ⟨done, path, pc, tls, rsp, obj, count, bytes, keep⟩ :=
    fillPayload code h.marker.start.start.exec writer.pc writer.target.1 writer.target.2
      writer.source.1 writer.source.2.1 writer.source.2.2 nonempty limit marker.1
      (by omega) marker.2 source fit
      (readable (by decide)) (writableScript.field 28 4 (by decide)) read
      (by rw [dst]; exact writableScript.field 1 signature.length (by omega))
      (by rw [width]; exact separate (by decide) (by decide) (by decide))
      (liveSlot.storeField 28 4 (by decide))
      (by rw [dst]; exact fun i hi => le_trans short (field i hi))
      (by rw [dst]; exact liveSlot.storeField 1 signature.length (by omega))
  refine ⟨done, ⟨path, pc, ⟨rsp.trans writer.frame.1, tls.trans writer.frame.2⟩,
    obj, path.direction.trans writer.direction, .inl ⟨?_, by omega, rfl⟩, bytes⟩, ?_⟩
  · rw [width, ← total] at count
    exact count
  intro a n scratch script
  rw [dst] at keep
  exact (keep _ _ (script.storeField 28 4 (by decide))
    (script.storeField 1 signature.length (by omega))).trans
    (frame _ _ (scratch.storeField 64 8 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
