import BtcLean.Impl.ISA.X86.EngineWitnessFlagKey
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyEncoding

/-!
  # The linked x86-64 key parser receives an empty slice

  The two encoding calls return through their original frames. The
  parser reloads the key descriptor from those spills, even if empty.

  Checked claims:
  * A checked signature encoding return leads to the actual key primitive.
  * With DERSIG off, both nil returns follow from the engine flags alone.
  * The key request has zero length and a zero-byte read span.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {op : UInt8} {method : UInt8} {sig : List UInt8}
  {m : Memory} {a s t u : State} {flags : Script.Flags}

/-- After both encoding calls the primitive has the empty key, a readable
return slot and a writable spill, while the signature bytes stay intact. -/
theorem EmptyKeyParserCall.keyRequest {v : State}
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (path : EncodingPath t u v method) :
    KeyParserCall m flags i signature ⟨op, []⟩ method t u v := by
  have sg : DisjointRead valueFrame 200 (t.regs 7) signature.data.length :=
    parser.signatureGap (separate (by decide) (by decide) (by decide))
  have frame := path.held.frame
  have kept := path.held.kept
  obtain ⟨_, len, _, empty⟩ := parser.keyWords
  have sb := parser.sigBytes
  refine ⟨path, ?_, ⟨sb.1, sb.2.1, fun j hj =>
    (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩, ?_, parser.kept.trans kept⟩
  · obtain ⟨read, write, scratch⟩ := parseAccess path.stack
    refine ⟨path.pc, (parser.code 1 rfl).after kept, path.stack, by rw [path.stack, path.link],
      read, write, scratch, path.args.2.1.trans len, ?_, ?_⟩
    · rw [path.args.1]
      exact empty
    exact fun j hj => (Nat.not_lt_zero j hj).elim
  apply parser.fields.after
  intro addr width read
  exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The checked nil signature return advances to the key primitive with
the exact same empty slice, tracing the intervening instructions. -/
theorem EmptyKeyEncodingRequest.parseKeyAfter {y : State}
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (first : EncodingReturned permissions valueFrame u y) :
    ∃ out, KeyParserCall m flags i signature ⟨op, []⟩ method t u out ∧
      CheckedTrace permissions y out := by
  have parser := entry.parser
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
  exact ⟨out, parser.keyRequest path, trace⟩

/-- With DERSIG clear the linked encoding methods return nil and the
empty key reaches the checked key parser call. -/
theorem EmptyKeyEncodingRequest.parseKey
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (off : flags.derSig = false) :
    ∃ v, KeyParserCall m flags i signature ⟨op, []⟩ method t u v := by
  have parser := entry.parser
  obtain ⟨v, path⟩ := EncodingEntry.parseKeyWith (bits := btcdFlagArgument flags)
    entry.state entry.call entry.link parser.engine parser.guard
    (by rw [parser.engine]; exact parser.fields.argument)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipSignature flags off).2)
    (entry.code 2 rfl) (parser.code 3 rfl)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipKey flags).2)
    (verifier.loaded.encoding.after parser.path.kept)
  exact ⟨v, parser.keyRequest path⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
