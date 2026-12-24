import BtcLean.Impl.ISA.X86.VerifyUnlockParserFailure
import BtcLean.Impl.ISA.X86.EvalPubKeyDer

/-!
  # A successful SEC1 parse reaches the x86-64 lax DER call

  Every admitted reply leaves the shortened vector intact. The
  verifier reads its endpoints and subtracts them to obtain the
  actual byte count. The next output is the verifier's second local
  object, directly above the parsed key.

  Checked claims:
  * Success on the original SEC1 input reaches the linked DER parser.
  * The passed data, length and all bytes match the shortened vector.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

variable {e q w out : State}

/-- The verifier entered the DER routine with its own link, the
preserved checker data and the real signature prefix. -/
structure AtDerEntry (signature : List UInt8) (y b e : State) : Prop where
  /-- Every instruction from the SEC1 reply to this entry was checked. -/
  path : CheckedTrace permissions b e
  /-- The actual call reaches the pinned parser. -/
  pc : e.pc = coreAMD64ParseDerLaxBase
  /-- The caller link and the new stack top have the prescribed addresses. -/
  stack : e.regs 4 = derSP + 120 ∧
    readLE e.mem (derSP + 120) 8 = coreAMD64PubKeyVerifyBase + 165
  /-- The parser receives its output, data and exact shortened size. -/
  args : e.regs 7 = verifySP + 64 ∧ e.regs 6 = payload 4 ∧
    e.regs 2 = word signature.dropLast.length
  /-- Each byte of the shortened signature prefix remains readable. -/
  data : UserSpan permissions.readable (e.regs 6) signature.dropLast.length ∧
    ∀ j, ∀ hj : j < signature.dropLast.length,
      e.mem (e.regs 6 + word j) = signature.dropLast[j].toBitVec
  /-- The signature object, digest and key object are in the three saved registers. -/
  pointers : e.regs 3 = verifySP + 64 ∧ e.regs 5 = y.regs 12 ∧ e.regs 12 = verifySP
  /-- The link lies below the key object returned by the previous parser. -/
  beforeKey : Scan.Framed b.mem e.mem 0x27000 848
  /-- The verifier retains the checker operands. -/
  kept : e.regs 13 = y.regs 13 ∧ e.regs 14 = y.regs 14 ∧ e.regs 15 = y.regs 15
  /-- The thread base and clear direction are inherited. -/
  thread : e.fsBase = 0x6000 ∧ e.directionFlag = false
  /-- The guard, return link and registers remain saved. -/
  saved : VerifySaved y e.mem
  /-- The checker and higher memory are unchanged. -/
  frame : Scan.Framed y.mem e.mem 0x27000 1024

/-- Every successful SEC1 response enters the linked DER routine
with the actual data pointer, count and shortened signature bytes. -/
theorem LegacyHashReturn.enterDer
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (parsed : Spend.keyParses key = true) (call : AtPublicParser key y k)
    (reply : PublicReply encode k b) : ∃ e, AtDerEntry signature y b e := by
  let _ := Core.Legacy.caller tx i coin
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
  rw [vec, kept.1, kept.2.1, BitVec.add_comm (payload 4), BitVec.add_sub_cancel] at len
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
  have limit : (payload 4).toNat + 520 ≤ 0x90000000 := by decide
  have clear : DisjointRead 0x27000 1024 (payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨readable (by omega), fun j hj =>
    (frame.byte clear (hj.trans_le fit)).trans (h.shorter.2 j hj)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
