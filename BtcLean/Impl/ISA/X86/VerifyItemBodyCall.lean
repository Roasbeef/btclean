import BtcLean.Impl.ISA.X86.VerifySavedPairHeaderRoute
import BtcLean.Impl.ISA.X86.VerifyUnlockSigSpills
import BtcLean.Impl.ISA.X86.VerifySavedPairBodyCall
import BtcLean.Impl.ISA.X86.VerifyItemHeaderKeeps

/-!
  # Both byte-count branches retain the original register saves with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The measured size selects the inline shift or a growth call.
  * The eight saved words still name the builder input and its return.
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

/-- With at most 27 signature bytes the linked call requests an
empty shift from the first free byte to the new end. -/
theorem startItemInline
    (h : AtCapacity signature ptr y x)
    (header : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (short : signature.length ≤ 27) : ∃ stub, PayloadCall signature ptr x stub := by
  have pc := h.pc
  rw [ite_eq_left short] at pc
  have ex := header.marker.start.start.exec
  have code := header.image
  rw [← h.mem] at code
  obtain ⟨_, a, before, next, fs, mem, rsp, obj, endAt, src, len, hi, zero⟩ :=
    inlineEnd (f := x.flags) (fs := x.fsBase) code ex h.dst h.width.1
  rw [← pc] at before
  have path : CheckedTrace permissions x a := before
  rw [← mem] at code
  obtain ⟨_, stub, steps, target, tls, saved, top, dst, atEnd, lo, n, last, dest, first, count⟩ :=
    shiftPayload (f := a.flags) (fs := a.fsBase) code ex
      (rsp.trans h.top) endAt (len.trans h.source.2.1) (by omega) (zero.trans h.count)
      (writable (by decide) (by decide))
  rw [← next] at steps
  refine ⟨stub, path.trans steps, ?_, top, tls.trans (fs.trans h.tls), dst.trans obj,
    ⟨lo.trans (src.trans h.source.1), n, last.trans (hi.trans h.source.2.2)⟩, ?_⟩
  · rw [saved, mem, bodyLink, ite_eq_left short]
  dsimp only
  rw [ite_eq_left short]
  exact ⟨target, atEnd, dest, first, count⟩

/-- Encoded pushes larger than the inline object call the capacity
helper on that same object with the exact half-growth request. -/
theorem startItemGrowth
    (h : AtCapacity signature ptr y x)
    (header : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub, PayloadCall signature ptr x stub := by
  have pc := h.pc
  rw [ite_eq_right (by omega)] at pc
  have code := header.image
  rw [← h.mem] at code
  obtain ⟨_, stub, steps, target, fs, saved, top, dst, width, lo, old, len, hi, obj, cap⟩ :=
    growCall (f := x.flags) (fs := x.fsBase) code header.marker.start.start.exec
      h.top h.dst h.total ((Spend.signatureGrowth limit).2 large)
      (Spend.signatureTotal limit) (writable (by decide) (by decide))
  rw [← pc] at steps
  refine ⟨stub, steps, ?_, top, fs.trans h.tls, dst, ⟨lo.trans h.source.1,
    len.trans h.source.2.1, hi.trans h.source.2.2⟩, ?_⟩
  · rw [saved, bodyLink, ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega)]
  exact ⟨target, width.trans h.width.1, old.trans h.width.2, obj, cap⟩

/-- The checked call on either path preserves a clear direction flag
and installs its exact readable link in the builder's stack frame. -/
theorem itemSavedLink
    (h : PayloadCall signature ptr x stub)
    (header : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) :
    stub.directionFlag = false ∧ (stub.regs 4).toNat % 16 = 8 ∧
      UserSpan permissions.readable (stub.regs 4) 8 ∧
      readLE stub.mem (stub.regs 4) 8 = bodyLink signature := by
  rw [h.top, h.mem, Scan.read_eight]
  exact ⟨h.trace.direction.trans (cap.trace.direction.trans header.ready.direction),
    by decide, readable (by decide), rfl⟩

/-- All eight words survive the three marker branches at +90. -/
theorem ItemSignatureHeader.saved
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y) :
    BuilderSaved y.mem t.regs := by
  let saved := storeLE 8 (Eval.Signature.prologue t.mem builderSP t.regs)
    (builderSP + 8) (readLE t.mem (0x6000 + 40) 8)
  have before : HeaderReads saved z.mem := by
    intro a k stack _
    have gap : DisjointRead (builderSP + markerOffset signature.length) 1 a k := by
      unfold markerOffset
      split_ifs
      · exact stack.storeField 75 1 (by decide)
      · exact stack.storeField 76 1 (by decide)
      · exact stack.storeField 78 1 (by decide)
    have link : DisjointRead (builderSP - 8) 8 a k := stack.storeField 64 8 (by decide)
    rw [h.marker.start.called.stores, marked, link.read_store, gap.read_store,
      h.marker.start.start.path.tls]
  have keep : HeaderReads saved y.mem := by
    intro a k stack obj
    rw [h.ready.frame _ _ stack obj, h.marker.returned.frame _ _ (stack.storeField 0 64
      (by decide)) obj, before _ _ stack obj]
  have ret := h.marker.start.start.links.1
  rw [h.marker.start.start.top] at ret
  change readLE t.mem (builderSP + 72) 8 = _ at ret
  unfold HeaderReads at keep
  simp (disch := first | apply separate <;> decide | fail) only
    [BuilderSaved, keep, saved, Eval.Signature.prologue, DisjointRead.read_store,
      Scan.read_eight, true_and, ret]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
