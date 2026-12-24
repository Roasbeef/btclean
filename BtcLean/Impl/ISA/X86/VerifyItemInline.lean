import BtcLean.Impl.ISA.X86.VerifyItemBodyCall
import BtcLean.Impl.ISA.X86.VerifyUnlockSigInline
import BtcLean.Impl.ISA.X86.VerifySavedPairInline

/-!
  # The inline signature bytes for the flagged path with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The shift receives the resolved zero-length request.
  * The payload loop writes the exact canonical signature push.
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

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original direct path reaches memmove, checks its resolved
target and receives the concrete response at the +150 return. -/
theorem inlineItemShift
    (call : PayloadCall signature ptr x stub)
    (header : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x)
    (size : hash.length = 20) (short : signature.length ≤ 27) :
    ∃ back, DirectShift signature stub back := by
  have same := header.ready.path
  rw [HeaderPath, ite_eq_left (by omega)] at same
  have request := call.request
  dsimp only at request
  rw [ite_eq_left short, Spend.signatureHeader_length (by omega), ite_eq_left (by omega)] at request
  obtain ⟨pc, _, dst, src, len⟩ := request
  obtain ⟨_, align, read, saved⟩ := itemSavedLink call header cap
  rw [call.top] at align read saved
  rw [bodyLink, ite_eq_left short] at saved
  have path := cap.trace.trans call.trace
  rw [same] at path
  have room : UserSpan permissions.writable (pushObject + 1) 28 :=
    writable (by decide) (by decide)
  exact header.marker.shift size path pc call.top align read saved (by decide)
    src dst (readable (by decide)) (room.field signature.length 1 (by omega)) len

/-- The concrete stack allocation supplies a readable, nonwrapping
source vector containing all bytes of the selected signature. -/
theorem ItemSignatureHeader.input
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (nonempty : 0 < signature.length) (bound : signature.length ≤ 520) :
    UserSpan permissions.readable ptr signature.length ∧
      Core.ScriptRange y.mem ptr (ptr + word signature.length) signature ∧
      ∀ a k, Span live a k → DisjointRead a k ptr signature.length := by
  have fresh := h.stack.storage.2.1.fresh
    (show (ptr, signature) ∈ [(ptr, signature), (address, key)] by simp) nonempty
  have stop := fresh.2.2.2.1
  obtain ⟨_, _, _, _, source, _⟩ := h.payload bound
  refine ⟨fresh.1.2.1, ⟨?_, by omega, source.2⟩, fun _ _ live => (fresh.apart live).flip⟩
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : signature.length < 2 ^ 64),
    Nat.mod_eq_of_lt stop]

/-- The direct branch writes the full signature push inside the
local script object and keeps every other read outside the link. -/
theorem fillItemInline
    (shift : DirectShift signature stub back)
    (call : PayloadCall signature ptr x stub)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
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
  obtain ⟨read, input, away⟩ := h.input nonempty limit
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
