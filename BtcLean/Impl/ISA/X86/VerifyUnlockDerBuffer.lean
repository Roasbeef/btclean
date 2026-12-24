import BtcLean.Impl.ISA.X86.VerifyUnlockDerOperand
import BtcLean.Impl.ISA.X86.EvalPubKeyDerFill

/-!
  # The x86-64 DER parser fills the verifier's compact input

  The initializer can use its scratch and change every volatile
  register. The surviving pointers and original argument bytes
  suffice for both checked field copies.

  Checked claims:
  * Every admitted initializer reply reaches the populated buffer
    with the original key object and DER return frame intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}

/-- The complete compact input is in memory after both checked copies. -/
structure AtBuffer (left right : List UInt8) (b e q t : State) : Prop where
  /-- The measured path starts at the initializer's return. -/
  path : CheckedTrace permissions q t
  /-- The instruction pointer is at the second loop exit. -/
  pc : t.pc = coreAMD64ParseDerLaxBase + 1013
  /-- The overflow marker is clear and all three pointers are intact. -/
  args : t.regs 1 = 0 ∧ t.regs 4 = derSP ∧ t.regs 12 = verifySP + 64 ∧ t.regs 13 = derSP
  /-- The original high nonvolatile registers, thread base and direction survive. -/
  kept : t.regs 14 = e.regs 14 ∧ t.regs 15 = e.regs 15 ∧
    t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- Both 32-byte fields occur in the original order. -/
  data : (left ++ right).length = 64 ∧ FieldAt t.mem derSP (left ++ right)
  /-- The DER parser's own saved registers and return link survive. -/
  saved : DerSaved e t.mem
  /-- The verifier's key object is still the exact one from the SEC1 reply. -/
  publicKey : ShaReply.argument t.mem verifySP 64 = ShaReply.argument b.mem verifySP 64
  /-- The outer verifier saves and caller memory remain unchanged. -/
  frame : Scan.Framed e.mem t.mem 0x27000 984

/-- The whole signature prefix survives the initializer's scratch and result writes. -/
theorem AtDerEntry.fields (entry : AtDerEntry signature y b e)
    (pair : Pair32 signature.dropLast left right)
    (nonzero : left.head? ≠ some 0) (nonzero' : right.head? ≠ some 0)
    (frame : Scan.Framed e.mem m 0x27000 984) :
    signature.dropLast.length = 70 ∧ PairInput m (payload 4) left right := by
  have len : signature.dropLast.length = 70 := by
    rw [pair.2.2]
    simp [pair.1, pair.2.1]
  refine ⟨len, FieldAt.pair ?_ pair nonzero nonzero'⟩
  have gap : DisjointRead 0x27000 984 (payload 4) 70 :=
    separate (by decide) (by decide) (by decide)
  have input := entry.data.2
  rw [entry.args.2.1] at input
  exact fun j hj => (frame.byte gap (hj.trans_eq len)).trans (input j hj)

/-- Every initializer reply leads to the actual 64-byte input and the
same public key object for the later signature check. -/
theorem AtCompact.fill [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : Pair32 signature.dropLast left right)
    (nonzero : left.head? ≠ some 0) (nonzero' : right.head? ≠ some 0)
    (reply : CompactReply w q) : ∃ t, AtBuffer left right b e q t := by
  have post := reply.zeroes
  have frame : Scan.Framed e.mem q.mem 0x27000 984 := fun a n gap =>
    (h.request.frame reply a n gap).trans (h.frame a n gap)
  obtain ⟨len, fields⟩ := entry.fields pair nonzero nonzero' frame
  obtain ⟨mapped, ex⟩ := ((source.afterVerifier (nestedFrame entry.frame frame)).parsers size).der
  have pc := post.link.1.trans h.request.1.saved.1
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := post.kept
  have top : q.regs 4 = derSP := by rw [post.link.2, h.request.2.1]; rfl
  have gap : DisjointRead derSP 64 (payload 4) 70 :=
    separate (by decide) (by decide) (by decide)
  obtain ⟨_, t, ran, site, mem, fs, mark, stack, output, buf, high, last⟩ :=
    fields.fill (f := q.flags) (fs := q.fsBase) mapped ex
      (by rw [r3, h.length, entry.args.2.2, len]; rfl)
      (r5.trans (h.pointers.1.trans entry.args.2.1)) (readable (by decide))
      (r13.trans h.pointers.2.2) (writable (by decide) (by decide)) (by decide) (by decide) gap
  rw [← pc] at ran
  have path : CheckedTrace permissions q t := ran
  have low : Scan.Framed q.mem t.mem 0x27000 784 := by
    rw [mem]
    exact fun a n clear => pairBuffer_frame a n (clear.storeField 720 64 (by decide))
  refine ⟨t, path, site, ⟨mark, stack.trans top,
    output.trans (r12.trans (h.pointers.2.1.trans entry.args.1)), buf⟩,
    ⟨high.trans (r14.trans h.kept.1), last.trans (r15.trans h.kept.2),
      fs.trans (post.thread.1.trans h.thread), path.direction.trans post.thread.2⟩,
    ⟨pair.split.1, ?_⟩, (h.saved.afterReply h.request reply).afterClear low,
    (belowKey low (by decide)).trans (h.keepsKey entry reply), ?_⟩
  · rw [mem]
    exact fields.buffer pair gap
  exact fun a n clear => (low a n (fun j hj => (by decide : 784 ≤ 984).trans
    (clear j hj))).trans (frame a n clear)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
