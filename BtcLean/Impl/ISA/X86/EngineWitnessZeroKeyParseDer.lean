import BtcLean.Impl.ISA.X86.EngineWitnessDerKey
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyLength
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParseCall

/-!
  # The linked DERSIG return before parsing an empty key

  A valid DER prefix takes the measured nil return. The next call
  receives the original zero-length key, including its slice capacity.

  Checked claims:
  * The DER branch and the following key call share the same return.
  * With DERSIG clear or a valid DER prefix, the key request is reached.
  * Its actual argument is empty and the positive-key service declines it.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {op : UInt8} {sig : List UInt8} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The valid DER branch returns nil to the byte parser through the
actual caller frame for this empty-key request. -/
theorem DerBranch.passZeroKey
    (run : DerBranch m flags i signature method t u v z)
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (ok : DerFailure.classify signature.data = none) :
    ∃ y, Returns permissions z (· = y) ∧ EncodingReturned permissions valueFrame u y := by
  obtain ⟨pc, top, _, g, fs, lo, hi, wordAt, mem⟩ := run.result
  rw [ok] at pc
  change z.pc = btcdAMD64CheckSignatureEncodingBase + 452 at pc
  have fn := run.length.code
  rw [← mem] at fn
  have done := derReturn (r := z.regs) (f := z.flags) (fs := z.fsBase) fn.1 fn.2.1
    (by rw [wordAt, run.length.flagsWord]; exact (btcdFlagArgument_lowS flags).2)
    (readable (by decide)) (top.trans run.length.stack.1)
    (by rw [mem, run.length.link]; decide)
  rw [← pc] at done
  obtain ⟨pre, y, trace, ret, step, addr, rsp, bp, goroutine, tls, l, h, heap, ax, bx⟩ := done
  obtain ⟨thread, base, b, c⟩ := run.length.thread
  refine ⟨y, ⟨pre, y, trace, ret, step, rfl⟩,
    ⟨pre, y, run.length.trace.trans (run.trace.trans trace), ret, step, rfl⟩,
    ?_, rsp, bp.trans run.base, ?_, tls.trans (fs.trans base), l.trans (lo.trans b),
    h.trans (hi.trans c), ax, bx, heap.trans (mem.trans run.length.spills)⟩
  · rw [addr, mem, run.length.link, entry.link]
  exact goroutine.trans (g.trans (thread.trans entry.state.g.symm))

/-- The checked DERSIG return reaches the linked empty-key call with
the original signature after its encoding prefix passes. -/
theorem DerBranch.parseZeroKey
    (run : DerBranch m flags i signature method t u v z)
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (ok : DerFailure.classify signature.data = none) :
    ∃ out, DerKey m flags i signature ⟨op, []⟩ method t u v z out := by
  obtain ⟨y, tail, first⟩ := run.passZeroKey entry ok
  obtain ⟨out, call, trace⟩ := entry.parseKeyAfter verifier first
  exact ⟨out, run, ok, ⟨y, tail, first, trace⟩, call⟩

/-- If the selected flags permit the signature encoding then both
encoding checks finish and the primitive receives the exact empty key. -/
theorem EmptyKeyEncodingRequest.keyCall
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (allowed : flags.derSig = true → DerFailure.classify signature.data = none) :
    ∃ out, KeyParserCall m flags i signature ⟨op, []⟩ method t u out ∧
      (flags.derSig = true →
        ∃ v z, DerKey m flags i signature ⟨op, []⟩ method t u v z out) := by
  cases on : flags.derSig with
  | false =>
    obtain ⟨out, call⟩ := entry.parseKey verifier on
    exact ⟨out, call, by simp⟩
  | true =>
    obtain ⟨v, length⟩ := entry.length on
    obtain ⟨z, run⟩ := length.branch on
    obtain ⟨out, result⟩ := run.parseZeroKey entry verifier (allowed on)
    exact ⟨out, result.call, fun _ => ⟨v, z, result⟩⟩

/-- The linked primitive receives the original empty descriptor and
reads no key bytes. The existing positive-key response stays inapplicable. -/
theorem KeyParserCall.emptyKeyArguments {out : State}
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method t u out)
    (parser : EmptyKeyParserCall m flags i sig signature op s t) :
    out.regs 0 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    out.regs 3 = 0 ∧ out.regs 1 = sliceCapacity signature.byteSize sig.length op ∧
    UserSpan permissions.readable (out.regs 0) 0 ∧
    ShaReply.argument out.mem (out.regs 0) (out.regs 3) = [] ∧
    ∀ scratch, parseReply scratch out = none := by
  obtain ⟨ptr, len, cap⟩ := call.path.args
  obtain ⟨p, n, c, empty⟩ := parser.keyWords
  have zero := len.trans n
  refine ⟨ptr.trans p, zero, cap.trans c, ptr.symm ▸ empty, ?_, ?_⟩
  · rw [zero]
    rfl
  intro scratch
  have different : out.pc ≠ btcdAMD64ECDSASignatureParsesBase := by
    rw [call.path.pc]
    decide
  simp [parseReply, zero, different]

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
