import BtcLean.Impl.ISA.X86.VerifyItemBodyMove
import BtcLean.Impl.ISA.X86.VerifySavedPairBodyReturn

/-!
  # The external builder return carries the canonical push with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The copy loop publishes the complete push at the measured capacity.
  * The checked RET reaches +539 with the original flag word.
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

/-- The checked loop appends every signature byte, including the hash
type, and preserves the allocation fields and the rest of the frame. -/
theorem fillItemExternal (move : ExternalMove signature ptr back stub after)
    (g : Grew signature ptr y returned back)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (fresh : Core.Heap.Fresh (signatureLive array ptr address signature key)
      (UserPermit permissions.readable) (UserPermit permissions.writable)
      0 0 signatureBuffer (Spend.signatureCapacity (Script.pushEncoding signature).length))
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ done, AtPayloadEnd signature signatureBuffer after done ∧ BodyReads y.mem done.mem ∧
      readLE done.mem (pushObject + 8) 4 =
        word (Spend.signatureCapacity (Script.pushEncoding signature).length) := by
  have few : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have room := externalRoom large limit
  have fits : signatureBuffer.toNat + (Script.pushEncoding signature).length < 2 ^ 64 := by
    have := Spend.signatureTotal limit
    rw [show signatureBuffer.toNat = 0x4600000 from rfl]
    omega
  obtain ⟨read, _, away⟩ := h.input (by omega) limit
  obtain ⟨source, gap⟩ := externalItemPayload (move.reads g) h earlier (by omega) limit
  have obj := away pushObject 32 (held (by decide))
  have writer := move.writer
  have ex := h.marker.start.start.exec
  have code := Eval.preserve move.trace g.image ex
  rw [← move.shift.mem] at code
  obtain ⟨old, base, cap, head⟩ := move.storage g limit
  have separateObj : DisjointRead signatureBuffer 784 pushObject 32 :=
    separate (by decide) (by decide) (by decide)
  have portion := separateObj.storeField (Spend.signatureHeader signature).length
    signature.length (by omega)
  obtain ⟨done, path, pc, tls, rsp, dst, count, bytes, keep⟩ :=
    fillPayload code ex writer.pc writer.target.1 writer.target.2
      writer.source.1 writer.source.2.1 writer.source.2.2 (by omega) limit old
      (by omega) head source fits (readable (by decide)) (writable (by decide) (by decide)) read
      (by rw [writer.target.2]; exact fresh.2.1.field _ _ room.le)
      ((separateObj.field 28 4 (by decide)).flip.field 0 _ (by omega))
      (obj.storeField 28 4 (by decide))
      (by rw [writer.target.2]; exact portion.field 28 4 (by decide))
      (by rw [writer.target.2]; exact gap.storeField _ _ (by omega))
  rw [writer.target.2] at keep
  refine ⟨done, ⟨path, pc, ⟨rsp.trans writer.frame.1, tls.trans writer.frame.2⟩,
    dst, path.direction.trans writer.direction, .inr ⟨?_, ?_⟩, bytes⟩, ?_, ?_⟩
  · rw [count, Spend.signaturePush limit, List.length_append]
    congr 1
    omega
  · rw [keep _ _ (separate (by decide) (by decide) (by decide))
      (by simpa using portion.field 0 8 (by decide)), base]
  · intro a k spill script buf
    exact (keep _ _ (script.storeField 28 4 (by decide))
      (buf.storeField _ _ (by omega))).trans (move.reads g a k spill script buf)
  exact (keep _ _ (separate (by decide) (by decide) (by decide))
    (portion.field 8 4 (by decide))).trans cap

/-- A long signature reaches the same linked return as an inline push,
with the actual allocated capacity, full encoding and intact inputs. -/
theorem returnItemExternal
    (growth : GrownPath array ptr address signature key y x back)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (slots : array = Core.SequencePool.headers 4)
    (size : hash.length = 20) (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub after done last, ExternalMove signature ptr back stub after ∧
      AtPayloadEnd signature signatureBuffer after done ∧
      readLE last.mem (pushObject + 8) 4 =
        word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
      ItemAtPush hash signature key ptr address array signatureBuffer s t done last := by
  obtain ⟨_, _, _, _, req, alloc, g⟩ := growth
  have fresh := alloc.capacity req large limit
  obtain ⟨stub, after, moved⟩ := moveItemExternal g h fresh size large limit
  obtain ⟨done, point, frame, cap⟩ := fillItemExternal moved g h earlier fresh large limit
  have ex := h.marker.start.start.exec
  have code := Eval.preserve moved.trace g.image ex
  rw [← moved.shift.mem] at code
  obtain ⟨last, ret⟩ := finishItemBuilder point h frame (Eval.preserve point.path code ex)
  have reads : BodyReads y.mem last.mem := ret.mem.symm ▸ frame
  obtain ⟨source, _⟩ := reads.inputs h.source
  obtain ⟨saved, guard, mode, link, initial⟩ := h.marker.start.start.retained ret.reads
  exact ⟨stub, after, done, last, moved, point, ret.mem.symm ▸ cap,
    ret, source, itemsKept reads earlier slots h.stack, externalItemLocking reads h size,
    saved, guard, mode, link, initial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
