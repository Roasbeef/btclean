import BtcLean.Impl.ISA.RV64.EngineWitnessSignatureEncodingFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagKey

/-!
  # The empty public key at the RV64 parsing service

  The parser call uses the actual length and pointer from the original
  second push. A zero length requires no address to be dereferenced.

  Checked claims:
  * The selected engine reaches the linked key parser after the two
    checked encoding returns, including when DERSIG is disabled.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {sig : List UInt8} {signature : Script.Token} {op : UInt8} {method : UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- The key call receives the empty slice and preserves the signature.
The zero-length range requires no readable byte. -/
theorem SignatureEncodingFrame.keyRequest {v : State}
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (path : EncodingPath t u v method (btcdFlagArgument flags)) :
    KeyParserCall m flags i signature ⟨op, []⟩ method t u v := by
  refine ⟨path, ?_, entry.sigBytes.afterPolicy path.frame, ?_, parser.kept.trans path.held.kept⟩
  · refine ⟨path.pc, (parser.code 1 rfl).after path.held.kept, path.held.stack, path.link,
      ?_, writable (by decide) (by decide), path.args.2.1.trans parser.keyWords.2.1, ?_, ?_⟩
    · rw [path.held.stack]
      exact ⟨by decide, writable (by decide) (by decide)⟩
    · exact ⟨Nat.le_of_lt (v.regs 10).isLt, fun _ h => nomatch h⟩
    exact fun _ h => nomatch h
  apply entry.fields.after
  intro addr width read
  exact path.frame.1 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The selected invocation retains the exact saved parser state. -/
theorem SignatureEncodingFrame.held
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t) :
    EncodingState t u method (btcdFlagArgument flags) := by
  obtain ⟨ra, caller, k, n, c, x, y, z, vm⟩ := entry.call.saved
  exact
    ⟨entry.call.stack, entry.call.thread.trans parser.path.regs.2, entry.guard,
      entry.fields.argument, ⟨ra, caller, k, n, c, x, y, z, vm, entry.saved⟩,
      encodingKept entry.call⟩

/-- A checked nil response from this signature call leads through the
key check to the selected key primitive, beginning at that exact response. -/
theorem SignatureEncodingFrame.parseKeyAfter {y : State}
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (first : CheckedPolicy u y) :
    ∃ out, KeyParserCall m flags i signature ⟨op, []⟩ method t u out ∧
      CheckedTrace permissions y out := by
  have held := (entry.held parser).afterWith first.2.2.1 first.2.2.2.1 first.frame
  obtain ⟨out, path, trace⟩ := EncodingEntry.parseKeyAfter first held entry.call parser.engine
    (parser.code 5 rfl) (parser.code 2 rfl) (btcdFlagArgument_skipKey flags).1
  exact ⟨out, entry.keyRequest parser path, trace⟩

/-- The original consensus word with DERSIG off produces two checked
nil responses and the call to parse the selected key. -/
theorem SignatureEncodingFrame.parseKey
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (off : flags.derSig = false) :
    ∃ v, KeyParserCall m flags i signature ⟨op, []⟩ method t u v := by
  have state := entry.held parser
  obtain ⟨v, path⟩ := EncodingEntry.parseKeyWith state entry.call parser.engine
    (entry.code 3 rfl) (parser.code 5 rfl) (parser.code 2 rfl)
    (btcdFlagArgument_skipSignature flags off).1 (btcdFlagArgument_skipKey flags).1
  exact ⟨v, entry.keyRequest parser path⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
