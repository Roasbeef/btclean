import BtcLean.Impl.ISA.RV64.EngineWitnessSignatureEncodingFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.RV64.ExecuteSignatureLength
import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyFrame
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The actual RV64 signature length branches under DERSIG

  The checker reads the constructor's flag word and the parser's
  shortened length. Its first store saves the parser link and its
  second saves the signature pointer.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * Both signed comparisons use the represented signature prefix length.
  * The method byte, return link, slice and selected engine fields survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- The DERSIG prologue reaches the selected error or content branch
and preserves every input byte and both of its own saved words. -/
structure SignatureLength (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (method : UInt8) (t u v : State) : Prop where
  /-- All instructions and accesses came from the reached encoding call. -/
  trace : CheckedTrace permissions u v
  /-- The actual body length selects the next instruction. -/
  pc : v.pc = btcdRV64CheckSignatureEncodingBase +
    (if signature.data.dropLast.length < 8 then 1052
     else if 72 < signature.data.dropLast.length then 998 else 90)
  /-- The checker owns its new frame and retains the same goroutine. -/
  stack : v.regs 2 = policySP ∧ v.regs 27 = 0x6000
  /-- The actual loaded word is the original consensus argument. -/
  flagsWord : v.regs 5 = btcdFlagArgument flags
  /-- The receiver is the selected engine. -/
  engine : v.regs 10 = window 0
  /-- The live slice designates just the bytes before the saved method. -/
  args : v.regs 11 = t.regs 13 ∧ v.regs 12 = word signature.data.dropLast.length ∧
    v.regs 13 = t.regs 15
  /-- The complete payload remains readable at the live data pointer. -/
  bytes : ParserSlice m v.mem (v.regs 11) (t.regs 14) signature.data
  /-- The two stores preserve the original link and operand pointer. -/
  spills : v.mem = policySpills u.mem policySP (u.regs 1) (u.regs 11)
  /-- The hash-type word is unchanged. -/
  saved : (readLE v.mem (encodingSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The reached state retains the complete engine fields. -/
  fields : ConstructorView m v.mem flags i
  /-- The caller's protected memory is intact. -/
  kept : Core.Heap.Preserved live old 296 m v.mem
  /-- The linked checker remains executable at the branch destination. -/
  code : Loaded live old v.mem btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding
    (TextAccess permissions btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding.size)

/-- A signature frame under DERSIG reaches the actual comparison
of the signature length after dropping its hash-type byte. -/
theorem SignatureEncodingFrame.length
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : SignatureParserFrame m flags i signature s t) (on : flags.derSig = true) :
    ∃ v, SignatureLength m flags i signature method t u v := by
  have code := entry.code (base := btcdRV64CheckSignatureEncodingBase)
    (bytes := btcdRV64CheckSignatureEncoding) 3 rfl
  have site : PolicySite btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding :=
    .inl ⟨rfl, rfl⟩
  have thread := entry.call.thread.trans parser.path.regs.2
  obtain ⟨a, load, pc, top, g, value, vm, ptr, count, cap, heap⟩ :=
    site.load (sp := policySP) (bits := btcdFlagArgument flags) entry.call.pc code.1 code.2.1
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (writable (by decide) (by decide)) (by decide) entry.call.stack
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, entry.guard]; decide)
      (by rw [entry.engine]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [entry.engine]; simpa using entry.fields.argument)
      (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
  have frame : PolicyFrame u.mem a.mem := by rw [heap]; exact policyFrame_spills
  have image := code.after frame.kept
  obtain ⟨v, route, branch, sp, goroutine, bits, engine, data, len, capacity, same⟩ :=
    signatureLength (r := a.regs) image.1 image.2.1
      (by rw [value]; exact (btcdFlagArgument_der flags).1.trans on)
      (count.trans entry.prefixBytes.1)
      (by rw [List.length_dropLast]; exact (Nat.sub_le _ _).trans entry.sigBytes.2.2.2.2)
  rw [← pc] at route
  have pointer := data.trans (ptr.trans entry.call.slice.1)
  have held : PolicyFrame u.mem v.mem := same.symm ▸ frame
  refine ⟨v, load.trans route, branch, ⟨sp.trans top, goroutine.trans (g.trans thread)⟩,
    bits.trans value, engine.trans (vm.trans entry.engine),
    ⟨pointer, len.trans (count.trans entry.prefixBytes.1),
      capacity.trans (cap.trans entry.call.slice.2.2)⟩, ?_, same.trans heap, ?_, ?_,
    entry.kept.trans held.kept, code.after held.kept⟩
  · rw [pointer]
    have bytes := entry.sigBytes
    exact ⟨bytes.1, bytes.2.1, fun j hj =>
      (held.kept.byte bytes.2.1.backing bytes.2.1.outside hj).trans (bytes.2.2.1 j hj),
      bytes.2.2.2⟩
  · rw [held.1 _ _ (separate (by decide) (by decide) (by decide))]
    exact entry.saved
  apply entry.fields.after
  intro addr n read
  exact held.1 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- On the original DERSIG word, the mapped checker follows the two
length comparisons using the selected signature without its method byte. -/
theorem EncodingRequest.length (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) (on : flags.derSig = true) :
    ∃ v, SignatureLength m flags i signature method t u v :=
  entry.signatureFrame.length parser.signatureFrame on

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
