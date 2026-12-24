import BtcLean.Impl.ISA.X86.VerifySavedPairMethodThrough
import BtcLean.Impl.ISA.X86.VerifyUnlockParserPublic

/-!
  # The checked verifier call after either flagged digest path

  Use the installed checker object and the restored registers to
  enter the linked public key verifier. The verifier reads its own key
  tag and passes the actual copied key to the SEC1 parser.

  Checked claims:
  * The call and prologue reach the tag load with the original checker saved.
  * Both supported tag lengths reach the parser with exactly the second unlocking push.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Legacy (image)
open Eval.PubKey
open private tagOfCopy from BtcLean.Impl.ISA.X86.VerifyUnlockParserPublic

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y : State}
  {tx : Tx} {i : Nat} {coin : Coin}

/-- The installed checker reaches the tag test in the linked public
key verifier with its original operands and digest still in memory. -/
theorem MethodDigest.verifyTag
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) : ∃ a, AtVerifyTag y a := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨pc, top, _, obj, _, _, _, _, _, tls, _⟩ := h.checker
  obtain ⟨vptr, _, slot, code⟩ := h.memory.source.checker size
  obtain ⟨_, e, called, site, thread, mem, stack, pub, digest, vec, bx, bp, r12, r13, r14, r15⟩ :=
    Eval.PubKey.dispatch (f := y.flags) (fs := y.fsBase) code
      (executable (by decide) (by decide +kernel)) top obj vptr slot
      (readable (by decide)) (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide))
  rw [← pc] at called
  have call : CheckedTrace permissions y e := called
  obtain ⟨image, access⟩ := (h.memory.source.parsers size).verify
  have seg := thread.trans tls
  have link : readLE e.mem (verifySP + 168) 8 = coreAMD64CheckECDSASignatureBase + 432 := by
    rw [mem]
    exact Scan.read_eight ..
  obtain ⟨_, a, path, next, fs, savesAt, rsp, sig, out, keyAt, u13, u14, u15⟩ :=
    Eval.PubKey.save (f := e.flags) (fs := e.fsBase) (sp := verifySP)
      (Eval.preserve call image access) access stack (writable (by decide) (by decide))
      (by rw [seg]; exact readable (by decide))
      (by rw [seg]; exact separate (by decide) (by decide) (by decide))
  rw [show coreAMD64PubKeyVerifyBase + 0 = coreAMD64PubKeyVerifyBase by decide, ← site] at path
  refine ⟨a, ⟨e, call, site, path⟩, next, ⟨rsp, keyAt.trans pub⟩,
    ⟨sig.trans vec, out.trans digest, u13.trans r13, u14.trans r14, u15.trans r15, fs.trans seg⟩,
    ?_, ?_⟩
  · rw [savesAt, seg]
    exact verifySaved link bx bp r12
  rw [savesAt]
  intro addr n gap
  rw [saves_frame _ verifySP _ _ addr n (gap.storeField 848 168 (by decide)), mem]
  exact (gap.storeField 1016 8 (by decide)).read_store _ _

/-- The installed verifier calls the linked SEC1 routine with exactly
the second push, including both compressed and full-size keys. -/
theorem MethodDigest.publicParser
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key) :
    ∃ k, AtPublicParser key y k := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨a, start⟩ := h.verifyTag size
  obtain ⟨entry, outer, entryPC, beginPath⟩ := start.path
  obtain ⟨_, _, _, _, _, _, _, _, pub, _, clear⟩ := h.checker
  have first := start.args.2.trans pub
  have copy : DisjointRead 0x27000 1024 (y.regs 15) 65 := by
    rw [pub]
    exact separate (by decide) (by decide) (by decide)
  obtain ⟨tag, byte, valid, length, bound⟩ := tagOfCopy shape h.keyBytes
  have data : a.mem (a.regs 7) = tag.toBitVec := by
    rw [start.args.2, ← byte]
    simpa [word] using start.frame.byte copy (by decide : 0 < 65)
  have images := (h.memory.source.afterVerifier start.frame).parsers size
  obtain ⟨_, b, measured, pc, tls, mem, count, sp', bx, bp, keyAt, u13, u14, u15⟩ :=
    Eval.PubKey.measure (f := a.flags) (fs := a.fsBase) images.verify.1 images.verify.2
      tag data (by rw [first]; exact readable (by decide)) valid
  rw [← start.pc] at measured
  have trace : CheckedTrace permissions a b := measured
  have stack := sp'.trans start.args.1
  obtain ⟨_, k, called, target, thread, written, top, ctx, out, inputAt, len, vec, digest,
      store, r13, r14, r15⟩ :=
    callParser (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve trace images.verify.1 images.verify.2) images.verify.2
      (by rw [mem]; exact images.slot.1) images.slot.2
      (by rw [stack]; exact writable (by decide) (by decide))
  rw [← pc] at called
  have path := beginPath.trans (trace.trans called)
  have result := out.trans stack
  have args := inputAt.trans (keyAt.trans first)
  rw [stack] at written top
  have inner : Scan.Framed a.mem k.mem 0x27000 984 := by
    rw [written, mem]
    exact fun _ _ gap => (gap.storeField 840 8 (by decide)).read_store _ _
  have frame : Scan.Framed y.mem k.mem 0x27000 1024 := fun _ _ gap =>
    (inner _ _ (fun j hj => (by decide : 984 ≤ 1024).trans (gap j hj))).trans (start.frame _ _ gap)
  have loaded := (h.memory.source.afterVerifier frame).parsers size
  obtain ⟨vecAt, digestAt, h13, h14, h15, seg⟩ := start.live
  refine ⟨k, ⟨entry, outer, entryPC, path⟩, ⟨?_, top, result, args, ?_⟩, store.trans stack, bound,
    ⟨vec.trans (bx.trans vecAt), digest.trans (bp.trans digestAt),
      r13.trans (u13.trans h13), r14.trans (u14.trans h14), r15.trans (u15.trans h15),
      thread.trans (tls.trans seg)⟩, start.saved.after inner, frame⟩
  · refine ⟨target, loaded.pub, ⟨ctx, loaded.context⟩, ⟨?_, by rw [top]; decide⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (CheckedTrace.direction (outer.trans path)).trans clear
    · rw [top, written]
      exact ⟨Scan.read_eight .., readable (by decide), by decide⟩
    · rw [top]
      exact ⟨by decide, writable (by decide) (by decide)⟩
    · rw [result]
      exact writable (by decide) (by decide)
    · refine ⟨?_, ?_⟩
      · rw [args]
        exact readable (by
          have eq : (checkerSP + 80).toNat = 160848 := rfl
          omega)
      intro j hj
      rw [inputAt, keyAt, start.args.2, frame.byte copy (hj.trans_le bound), h.keyBytes j hj]
    rw [args, result, top]
    have full : DisjointRead verifySP 64 (checkerSP + 80) 65 :=
      separate (by decide) (by decide) (by decide)
    exact ⟨fun j hj => full j (hj.trans_le bound), separate (by decide) (by decide) (by decide)⟩
  rw [len, count, length]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
