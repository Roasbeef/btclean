import BtcLean.Impl.ISA.X86.VerifyUnlockSigExternalFrame

/-!
  # The move after relocating the signature header

    The source is the current end of the external script and the
  destination is the future end. Both positions are in the measured
  allocation because the capacity exceeds the complete push length.

  Checked claims:
  * The checked builder calls memmove with an empty suffix.
  * The resolved response resumes with the original signature bounds.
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

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The external branch executes the shift and reaches the payload loop
with the relocated destination and the original signature bounds. -/
structure ExternalMove (signature : List UInt8) (ptr : Word) (back stub done : State) : Prop where
  /-- The instructions following growth reach the linked import. -/
  trace : CheckedTrace permissions back stub
  /-- The resolved copy reply uses the actual argument and result addresses. -/
  shift : BuilderShift (builderSP - 8) (coreAMD64BuildSignatureScriptBase + 150)
    (signatureBuffer + word (Spend.signatureHeader signature).length)
    (signatureBuffer + word (Spend.signatureHeader signature).length + word signature.length)
    stub done
  /-- The return arguments describe the original source and the relocated destination. -/
  writer : PayloadWriter signature ptr signatureBuffer done
  /-- Only the pushed return address was written. -/
  frame : Scan.Framed back.mem done.mem (builderSP - 8) 8

/-- Even the byte at the future end of the push fits in the measured
capacity returned on the growth branch. -/
theorem externalRoom (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    (Spend.signatureHeader signature).length + signature.length <
      Spend.signatureCapacity (Script.pushEncoding signature).length := by
  have room := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).2.2
  rwa [Spend.signaturePush limit, List.length_append] at room ⊢

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The code reached after growth calls the resolved move with count
zero and comes back to the payload loop with a live external pointer. -/
theorem Grew.move (g : Grew signature ptr y returned back)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (fresh : Core.Heap.Fresh (signatureLive array ptr address signature key)
      (UserPermit permissions.readable) (UserPermit permissions.writable)
      0 0 signatureBuffer (Spend.signatureCapacity (Script.pushEncoding signature).length))
    (size : hash.length = 20) (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub done, ExternalMove signature ptr back stub done := by
  have few : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have ex := h.marker.start.start.exec
  obtain ⟨_, mid, first, next, tls, mem, sp', rbx, cursor, lo, len, hi, zero⟩ :=
    externalEnd (fs := back.fsBase) (f := back.flags) g.image ex g.target.1 g.target.2.1
      g.target.2.2 g.storage.1 g.storage.2.1 (readable (by decide)) few
  rw [← g.pc] at first
  obtain ⟨_, stub, call, pc, seg, saved, top, obj, off, arg, n, endAt, dst, src, count⟩ :=
    shiftPayload (f := mid.flags) (fs := mid.fsBase) (Eval.preserve first g.image ex) ex
      (sp'.trans g.frame.1) cursor (len.trans g.source.2.1) limit zero
      (writable (by decide) (by decide))
  rw [← next] at call
  have path : CheckedTrace permissions back stub := first.trans call
  have load := (g.reads.inputs h.source).1.memmove size
  have supply : Supply back.mem (issued back.mem) := ⟨rfl, load⟩
  have room := externalRoom large limit
  have writableAt : UserSpan permissions.writable
      (signatureBuffer + word (Spend.signatureHeader signature).length + word signature.length)
      1 := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact fresh.2.1.field _ 1 room
  obtain ⟨done, shift⟩ := BuilderShift.ofResolved
    (link := coreAMD64BuildSignatureScriptBase + 150) (supply.path path).2
    (path.direction.trans g.frame.2.2) pc top (by decide) (readable (by decide))
    (by rw [saved, Scan.read_eight]) (by decide) src dst
    (fresh.1.2.1.field _ 1 (by omega)) writableAt count
  obtain ⟨pc', rsp, fs, keep⟩ := shift.resumed
  refine ⟨stub, done, path, shift, ⟨pc', ⟨rsp, fs.trans (seg.trans (tls.trans g.frame.2.1))⟩,
    shift.direction, ⟨(keep 3 (by decide)).trans (obj.trans rbx), (keep 5 (by decide)).trans off⟩,
    (keep 12 (by decide)).trans (arg.trans (lo.trans g.source.1)),
    (keep 14 (by decide)).trans n, (keep 15 (by decide)).trans
      (endAt.trans (hi.trans g.source.2.2))⟩, ?_⟩
  intro a k gap
  rw [shift.mem, saved, gap.read_store, mem]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
