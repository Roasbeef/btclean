import BtcLean.Impl.ISA.X86.VerifyItemEncodingGate
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagStrict

/-!
  # The actual DERSIG call on the first stack slot with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * A checked return through +163 carries the independent result on the DER prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- The caller's vector and link supply the checked DER predicate.
It returns exactly the prefix result through the original call. -/
theorem EncodingGate.itemStrict
    (g : EncodingGate flags signature ptr array s entry t)
    (h : ItemEncodingInput flags signature key array ptr address s)
    (nonempty : signature ≠ [])
    (yes : flags.derSig = true) : ∃ u, EncodingNested flags signature t u := by
  obtain ⟨mask, status, stop, start⟩ := g.inputs yes
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  obtain ⟨_, v, path, pc, tls, mem, top, lo, hi, kept, err⟩ :=
    Eval.Consensus.strictCall (fs := t.fsBase) (f := t.flags)
      (Eval.preserve (g.call.trace.trans g.trace) h.helper ex) ex g.frame.1
      (writable (by decide) (by decide))
  rw [← (show t.pc = coreAMD64CheckSignatureEncodingBase + 152 by rw [g.pc, yes]; rfl)] at path
  have trace : CheckedTrace permissions t v := path
  have changes : Scan.Framed s.mem v.mem findSP 192 := by
    rw [mem, g.mem, signatureSaves]
    exact Scan.Framed.write (by decide) (Scan.Framed.write (by decide) g.call.saves)
  obtain ⟨ne, bytes, gap, _, _⟩ := h.bytes nonempty
  have actual : Eval.Strict.Bytes permissions v.mem ptr signature :=
    ⟨bytes.access, fun i hi => (changes.byte gap hi).trans (bytes.source i hi)⟩
  have seg := tls.trans g.frame.2
  have link : readLE v.mem (findSP + 88) 8 = coreAMD64CheckSignatureEncodingBase + 163 := by
    rw [mem, Scan.read_eight]
  have text := executable (a := coreAMD64IsValidSignatureEncodingBase)
    (n := coreAMD64IsValidSignatureEncoding.size) (by decide) (by decide +kernel)
  have ret := Eval.Strict.predicate (sp := findSP + 64)
    (Eval.preserve (g.call.trace.trans (g.trace.trans trace)) h.strict text)
    text actual h.limit pc top (lo.trans start) (hi.trans stop) (readable (by decide))
    (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
    (gap.storeField 72 8 (by decide))
    (by rw [seg]; exact separate (by decide) (by decide) (by decide))
    (by change (readLE v.mem (findSP + 88) 8).toNat < 2 ^ 47; rw [link]; decide)
  obtain ⟨before, u, steps, decoded, checked, target, same, fs, rsp, bp, saved, bit⟩ := ret
  refine ⟨u, yes, ⟨v, trace, pc, lo, hi, before, u, steps, decoded, checked, rfl⟩,
    target.trans link, ?_, ⟨rsp, fs.trans seg⟩, ⟨bp.trans (kept.trans mask),
      saved.trans (err.trans status)⟩, ?_⟩
  · rw [same, mem]
    intro a n away
    exact ((away.storeField 72 8 (by decide)).read_store _ _).trans
      ((away.storeField 88 8 (by decide)).read_store _ _)
  rw [bit, Eval.Strict.derPrefix ne]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
