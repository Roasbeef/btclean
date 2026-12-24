import BtcLean.Impl.ISA.X86.VerifyUnlockDerBuffer
import BtcLean.Impl.ISA.X86.EvalPubKeyDerParsed

/-!
  # The x86-64 compact parser request after both DER copies

  The same compact routine receives a second request. This time
  the input is the exact concatenation of both fields and the
  saved return link selects the branch that checks its result.

  Checked claims:
  * The linked parser has the relocated context and a disjoint
    writable destination, separate from the key and the input.
  * Its readable input and saved link come from the checked caller.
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

/-- The populated request has a distinct link and the original output address. -/
def PairRequest (input : List UInt8) (s : State) : Prop :=
  ParserRequest s coreAMD64SecpParseCompactBase (coreAMD64ParseDerLaxBase + 782)
    coreAMD64SecpParseCompact input ∧ s.regs 4 = derSP - 8 ∧
    s.regs 6 = verifySP + 64 ∧ s.regs 2 = derSP ∧ input.length = 64

/-- At the second compact call the original key, DER saves and caller
memory coexist with the entire populated request. -/
structure AtPair (left right : List UInt8) (b e q s : State) : Prop where
  /-- Both field loops and the following call are part of one checked trace. -/
  path : CheckedTrace permissions q s
  /-- All data and permissions are present at the named service entry. -/
  request : PairRequest (left ++ right) s
  /-- The high nonvolatile registers and thread base still belong to the caller. -/
  kept : s.regs 14 = e.regs 14 ∧ s.regs 15 = e.regs 15 ∧ s.fsBase = 0x6000
  /-- The DER parser's saved state is still intact. -/
  saved : DerSaved e s.mem
  /-- All 64 bytes of the public key object still agree with the SEC1 response. -/
  publicKey : ShaReply.argument s.mem verifySP 64 = ShaReply.argument b.mem verifySP 64
  /-- No read beyond the verifier's local objects has changed. -/
  frame : Scan.Framed e.mem s.mem 0x27000 984

/-- The compact parser reads the exact supplied input from RDX. -/
theorem PairRequest.bytes {input : List UInt8} (h : PairRequest input s) :
    ShaReply.argument s.mem (s.regs 2) 64 = input :=
  ShaReply.reads (by rw [h.2.2.2.2]; rfl) (by rw [h.2.2.2.2]; decide) h.1.source.2

/-- The populated buffer reaches the second call with all parser
resources and a saved return to offset 782. -/
theorem AtBuffer.call [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtBuffer left right b e q t) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20) :
    ∃ s, AtPair left right b e q s := by
  have images := (source.afterVerifier (nestedFrame entry.frame h.frame)).parsers size
  obtain ⟨marker, top, result, input⟩ := h.args
  obtain ⟨_, s, ran, site, fs, mem, stack, ctx, output, buf, _, _, _, _, high, last⟩ :=
    callParsed (f := t.flags) (fs := t.fsBase) images.der.1 images.der.2
      top input result marker (writable (by decide) (by decide)) images.slot.2 images.slot.1
  rw [← h.pc] at ran
  have path : CheckedTrace permissions t s := ran
  have low : Scan.Framed t.mem s.mem 0x27000 784 := by
    rw [mem]
    exact fun _ _ clear => (clear.storeField 712 8 (by decide)).read_store _ _
  have frame : Scan.Framed e.mem s.mem 0x27000 984 := fun a n clear =>
    (low a n (fun j hj => (by decide : 784 ≤ 984).trans (clear j hj))).trans (h.frame a n clear)
  have after := (source.afterVerifier (nestedFrame entry.frame frame)).parsers size
  refine ⟨s, h.path.trans path, ⟨?_, stack, output, buf, h.data.1⟩,
    ⟨high.trans h.kept.1, last.trans h.kept.2.1, fs.trans h.kept.2.2.1⟩,
    h.saved.afterClear low, (belowKey low (by decide)).trans h.publicKey, frame⟩
  refine ⟨site, after.compact, ⟨ctx, after.context⟩,
    ⟨path.direction.trans h.kept.2.2.2, by rw [stack]; decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack, mem]
    exact ⟨Scan.read_eight .., readable (by decide), by decide⟩
  · rw [stack]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  · rw [output]
    exact writable (by decide) (by decide)
  · rw [buf]
    refine ⟨by rw [h.data.1]; exact readable (by decide), ?_⟩
    intro j hj
    have push : Scan.Framed t.mem s.mem (derSP - 8) 8 := by
      rw [mem]
      exact fun _ _ clear => clear.read_store _ _
    have gap : DisjointRead (derSP - 8) 8 derSP 64 :=
      separate (by decide) (by decide) (by decide)
    exact (push.byte gap (hj.trans_eq h.data.1)).trans (h.data.2 j hj)
  rw [output, buf, stack, h.data.1]
  exact ⟨separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
