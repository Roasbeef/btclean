import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.X86.EngineWitnessParseRequest
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The x86-64 key parser when DERSIG is off

  Two nil returns take the byte parser through the public-key
  encoding check and into ECDSAPubKeyParses on the selected key.

  Checked claims:
  * The linked primitive receives the complete, readable public key.
  * The pushed return link, writable spill and scratch area are available.
  * Both checks preserve the signature, method and original engine fields.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8} {sig : List UInt8}
  {m : Memory} {a s t u : State} {flags : Script.Flags}

/-- Both encoding methods returned nil. The linked parser has the
complete selected key and every permission for the existing service. -/
structure KeyParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t u v : State) : Prop where
  /-- Both returns and both caller continuations belong to the same execution. -/
  path : EncodingPath t u v method
  /-- The primitive receives exactly the selected key with its actual return link. -/
  request : ParseRequest v btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
    (btcdAMD64ParseBaseSigAndPubkeyBase + 331) key.data
  /-- The whole signature stays available to the caller. -/
  sigBytes : ParserSlice v.mem (t.regs 7) (t.regs 6) signature.data
  /-- The engine and input fields still have the original values. -/
  fields : ConstructorView m v.mem flags i
  /-- All live regions outside the caller frame remain intact. -/
  kept : Core.Heap.Preserved live old 296 m v.mem

/-- The checked parser path retains the selected input, signature and
all permissions used by the key parsing service. -/
theorem EncodingRequest.keyRequest {v : State}
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key])
    (path : EncodingPath t u v method) :
    KeyParserCall m flags i signature key method t u v := by
  obtain ⟨kg, sg⟩ := parser.separatedAt (atAddr := valueFrame) (count := 200) verifier seq
    (separate (by decide) (by decide) (by decide))
  have frame := path.held.frame
  have kept := path.held.kept
  have pk := parser.keyBytes
  have sb := parser.sigBytes
  refine ⟨path, ?_, ⟨sb.1, sb.2.1, fun j hj =>
    (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩, ?_, parser.kept.trans kept⟩
  · obtain ⟨read, write, scratch⟩ := parseAccess path.stack
    refine ⟨path.pc, (parser.code 1 rfl).after kept, path.stack, by rw [path.stack, path.link],
      read, write, scratch, path.args.2.1.trans pk.1, ?_, ?_⟩
    · rw [path.args.1]
      exact pk.2.1
    rw [path.args.1]
    exact fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj)
  apply parser.fields.after
  intro addr width read
  exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- A checked nil response from this signature call leads through the
key check to the selected key primitive, beginning at that exact response. -/
theorem EncodingRequest.parseKeyAfter {y : State}
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key])
    (first : EncodingReturned permissions valueFrame u y) :
    ∃ out, KeyParserCall m flags i signature key method t u out ∧
      CheckedTrace permissions y out := by
  obtain ⟨_, addr, rsp, bp, g, fs, lo, hi, nil, _⟩ := id first
  have held := entry.state.after bp g fs lo hi first.frame
  have back := addr.trans entry.link
  have base := parser.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl
  obtain ⟨w, start, pc, top, vm, ptr, len, cap, link, ready⟩ :=
    EncodingEntry.keyCallAfter back rsp nil held base
  obtain ⟨out, path, trace⟩ := EncodingEntry.parseKeyAfter (bits := btcdFlagArgument flags)
    first back start pc top vm ptr len cap link ready parser.engine parser.guard
    (by rw [parser.engine]; exact parser.fields.argument) base
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipKey flags).2)
    (verifier.loaded.encoding.after parser.path.kept)
  exact ⟨out, EncodingRequest.keyRequest parser verifier seq path, trace⟩

/-- Both nil returns occur for every consensus word with DERSIG off.
The linked call supplies the original key and all required permissions. -/
theorem EncodingRequest.parseKey (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) (off : flags.derSig = false) :
    ∃ v, KeyParserCall m flags i signature key method t u v := by
  obtain ⟨v, path⟩ := EncodingEntry.parseKeyWith (bits := btcdFlagArgument flags)
    entry.state entry.call entry.link parser.engine parser.guard
    (by rw [parser.engine]; exact parser.fields.argument)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipSignature flags off).2)
    (entry.code 2 rfl) (parser.code 3 rfl)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipKey flags).2)
    (verifier.loaded.encoding.after parser.path.kept)
  exact ⟨v, EncodingRequest.keyRequest parser verifier seq path⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
