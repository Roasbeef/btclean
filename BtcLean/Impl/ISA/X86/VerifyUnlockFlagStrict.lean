import BtcLean.Impl.ISA.X86.VerifyUnlockFlagGate

/-!
  # The actual DERSIG call on the first stack slot

  The nested link at +88 and the predicate spill at +72 both
  lie below the six outer saves. The signature is outside this
  frame by ownership of the first payload.

  Checked claims:
  * A checked return through +163 carries the independent result on the DER prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- The nested call checks the actual signature prefix and restores
the flag word, status address and outer stack pointer. -/
structure EncodingNested (flags : Script.Flags) (signature : List UInt8)
    (t u : State) : Prop where
  /-- Only DERSIG reaches this call. -/
  enabled : flags.derSig = true
  /-- The exact loaded extent and the checked return belong to one invocation. -/
  path : ∃ v, CheckedTrace permissions t v ∧ v.pc = coreAMD64IsValidSignatureEncodingBase ∧
    v.regs 7 = t.regs 14 ∧ v.regs 6 = t.regs 13 ∧ Returns permissions v (· = u)
  /-- Execution resumes directly after the call. -/
  pc : u.pc = coreAMD64CheckSignatureEncodingBase + 163
  /-- The two nested writes remain below the outer frame. -/
  reads : Scan.Framed t.mem u.mem findSP 96
  /-- The caller stack and guard base survive. -/
  frame : u.regs 4 = findSP + 96 ∧ u.fsBase = 0x6000
  /-- The flag word and error pointer are still available. -/
  inputs : u.regs 5 = argument flags ∧ u.regs 12 = registers 9
  /-- EAX is the strict predicate on the body, excluding the method. -/
  bit : u.regs 0 = if Der.isStrict signature.dropLast then 1 else 0

/-- The caller's vector and link supply the checked DER predicate.
It returns exactly the prefix result through the original call. -/
theorem EncodingGate.strictReturn
    (g : EncodingGate flags signature ptr array s entry t)
    (h : EncodingInput flags signature key array ptr address s)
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
  obtain ⟨ne, bytes, gap, _, _⟩ := h.bytes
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
