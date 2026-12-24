import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifier
import BtcLean.Impl.ISA.X86.VerifyUnlockDerOperand

/-!
  # The flagged caller at the linked signature parser

  Keep the original checker above every scratch write. Once SEC1
  succeeds, the verifier uses the shortened signature vector for its
  linked DER call and keeps the actual returned digest in RBP.

  Checked claims:
  * The original caller, flags and digest survive each nested verifier frame.
  * Every successful key reply reaches the DER call for the actual shortened signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Legacy (image)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y k b : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64}

/-- The verifier and parser preserve the original P2SH backup,
saved flag word and actual digest addressed by the checker's R12. -/
theorem MethodDigest.retained {m : Memory}
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (frame : Scan.Framed y.mem m 0x27000 1024) :
    CheckCaller flags signature key origin m ∧
      readLE m (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
      ShaReply.argument m (y.regs 12) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes := by
  obtain ⟨_, _, result, _, _, digest, _⟩ := h.checker
  have saved : Scan.Framed y.mem m 0x26058 5112 :=
    fun _ _ gap => frame _ _ (gap.storeField 4008 1024 (by decide))
  refine ⟨h.caller.belowWriter saved, ?_, ?_⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact h.saved.1
  rw [← h.digest, result, digest]
  have gap : DisjointRead 0x27000 1024 (checkerSP + 48) 32 :=
    separate (by decide) (by decide) (by decide)
  exact sameArgument fun _ hi => frame.byte gap hi

/-- Every successful SEC1 response enters the linked DER routine
with the actual data pointer, count and shortened signature bytes. -/
theorem MethodDigest.enterDer
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (parsed : Spend.keyParses key = true) (call : AtPublicParser key y k)
    (reply : PublicReply encode k b) : ∃ e, AtDerEntry signature y b e := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨test, vec, code⟩ := call.resume reply
  rw [keyCode, parsed] at code
  have source := h.memory.source.afterVerifier test.frame
  obtain ⟨mapped, ex⟩ := (source.parsers size).verify
  have header := vec.trans h.checker.2.2.2.2.2.2.1
  have gap : DisjointRead 0x27000 1024 (y.regs 13) 24 := by
    rw [h.checker.2.2.2.2.2.2.1]
    exact separate (by decide) (by decide) (by decide)
  have kept := h.shorter.1.after (fun j hj => test.frame _ _ (gap.field j 8 hj))
  obtain ⟨_, e, path, site, fs, mem, top, dest, start, len, r13, r14, r15, obj, msg, pub⟩ :=
    callDer (f := b.flags) (fs := b.fsBase) mapped ex code
      (by rw [header]; exact readable (by decide))
      (by rw [test.stack]; exact writable (by decide) (by decide))
  rw [← test.pc] at path
  have trace : CheckedTrace permissions b e := path
  rw [vec, kept.1] at start
  rw [vec, kept.1, kept.2.1, BitVec.add_comm (Core.SequencePool.payload 4),
    BitVec.add_sub_cancel] at len
  rw [test.stack] at mem top dest obj
  have beforeKey : Scan.Framed b.mem e.mem 0x27000 848 := by
    rw [mem]
    exact fun _ _ clear => (clear.storeField 840 8 (by decide)).read_store _ _
  have inner : Scan.Framed b.mem e.mem 0x27000 984 := fun _ _ clear =>
    beforeKey _ _ (fun j hj => (by decide : 848 ≤ 984).trans (clear j hj))
  have frame := nestedFrame test.frame inner
  obtain ⟨_, _, _, post⟩ := reply
  have digest := msg.trans (post.kept.2.1.trans call.live.2.1)
  have object := pub.trans (post.kept.2.2.1.trans call.object)
  refine ⟨e, trace, site, ⟨top, ?_⟩, ⟨dest, start, len⟩, ?_,
    ⟨obj, digest, object⟩, beforeKey,
    ⟨r13.trans test.kept.1, r14.trans test.kept.2.1, r15.trans test.kept.2.2⟩,
    ⟨fs.trans test.thread.1, trace.direction.trans test.thread.2⟩, test.saved.after inner, frame⟩
  · rw [mem]
    exact Scan.read_eight ..
  rw [start]
  have fit : signature.dropLast.length ≤ 520 := by rw [List.length_dropLast]; omega
  have limit : (Core.SequencePool.payload 4).toNat + 520 ≤ 0x90000000 := by decide
  have clear : DisjointRead 0x27000 1024 (Core.SequencePool.payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨readable (by omega), fun j hj =>
    (frame.byte clear (hj.trans_le fit)).trans (h.shorter.2 j hj)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
