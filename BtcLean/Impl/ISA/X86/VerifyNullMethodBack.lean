import BtcLean.Impl.ISA.X86.VerifyNullMethodReturn

/-!
  # All three x86-64 checker calls for OP_0

  Checked claims:
  * Both encoding checks and the signature method form a finite checked trace.
  * The entire continuation preserves every read outside its scratch and Boolean spill.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers reader signatureBuffer)
open Core.StackItems (Items)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back
    prev ip handler loop earlier returned : State}
  {items : Items}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- From the FindAndDelete return the checker must resume its
caller at the false-result test with both original slot registers. -/
structure NullMethodBack (flags : Script.Flags) (hash key : List UInt8) (array : Word)
    (last out back : State) : Prop where
  /-- Dispatch and return use the same reached method entry. -/
  path : ∃ result entry, NullMethod flags hash key array last out result entry ∧
    NullMethodReturned entry back
  /-- The entire continuation is a finite checked execution. -/
  trace : CheckedTrace permissions out back
  /-- Only the nested stack and success spill can have changed. -/
  reads : EncodingReads out.mem back.mem
  /-- The six registers still match the builder's return. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → back.regs j = last.regs j

/-- Both encoding calls and the dispatched method return on the same
trace. The method sees the real key, flag word and null first slot. -/
theorem NullBuiltPush.checkEmpty
    (b : NullBuiltPush flags hash key array origin start t done last)
    (inv : NullSigInvocation flags hash key origin checked handler start)
    (writes : FindWrites last.mem out.mem)
    (result : FindReturned last.regs (Script.payToPubKeyHashScript hash) 0 final out)
    (size : hash.length = 20) (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ back, NullMethodBack flags hash key array last out back := by
  obtain ⟨first, ready⟩ := b.encodingReady inv writes result size
  obtain ⟨r, enc⟩ := ready.checkBoth size
  obtain ⟨entry, gate⟩ := enc.enterMethod b writes size
  obtain ⟨back, h⟩ := gate.returnFalse pos limit
  refine ⟨back, ⟨r, entry, gate, h⟩, ?_, ?_, ?_⟩
  · obtain ⟨_, _, count, sig, pub⟩ := enc.path
    obtain ⟨_, dec, _, _, steps, _, jump, rfl⟩ := h.path
    exact count.trace.trans (sig.trace.trans (pub.trace.trans
      (gate.call.trace.trans (dec.trace.trans (steps.tail jump)))))
  · intro a n gap spill
    exact (h.reads a n (gap.storeField 64 216 (by decide))).trans
      ((gate.call.reads a n gap spill).trans (enc.reads a n (gap.storeField 96 192 (by decide))))
  exact fun j hj => (h.kept j hj).trans ((gate.call.saved j hj).trans (enc.saved j hj))

/-- The call sequence writes only inside the 368 bytes from the
lowest helper scratch word through the local locking program. -/
theorem NullMethodBack.frame
    (h : NullMethodBack flags hash key array last out back)
    (writes : FindWrites last.mem out.mem) :
    Scan.Framed last.mem back.mem findScratch 368 := by
  intro a n away
  have low := away.storeField 0 288 (by decide)
  exact (h.reads a n low (away.storeField 296 4 (by decide))).trans
    (writes a n low (away.storeField 336 32 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
