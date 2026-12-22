import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.RV64.EngineWitnessParseRequest
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The RV64 key parser when DERSIG is off

  The signature and key checks both return nil through their own
  saved links. The caller then reloads the actual key slice and
  calls ECDSAPubKeyParses.

  Checked claims:
  * The selected key reaches the primitive with its actual read permissions.
  * The stack link, writable spill and service scratch area are available.
  * Both checks preserve the signature, method and original engine fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- Both encoding methods returned nil. The linked parser has the
complete selected key and every permission for the existing service. -/
structure KeyParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t u v : State) : Prop where
  /-- Both returns and both caller continuations belong to the same execution. -/
  path : EncodingPath t u v method (btcdFlagArgument flags)
  /-- The primitive receives exactly the selected key with its actual return link. -/
  request : ParseRequest v btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data
  /-- The whole signature stays available to the caller. -/
  sigBytes : ParserSlice m v.mem (t.regs 13) (t.regs 14) signature.data
  /-- The engine and input fields still have the original values. -/
  fields : ConstructorView m v.mem flags i
  /-- All live regions outside the caller frame remain intact. -/
  kept : Core.Heap.Preserved live old 296 m v.mem

/-- The original consensus word with DERSIG off produces two checked
nil responses and the call to parse the selected key. -/
theorem EncodingRequest.parseKey (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) (off : flags.derSig = false) :
    ∃ v, KeyParserCall m flags i signature key method t u v := by
  obtain ⟨ra, caller, k, n, c, x, y, z, vm⟩ := entry.call.saved
  have state : EncodingState t u method (btcdFlagArgument flags) :=
    ⟨entry.call.stack, entry.call.thread.trans parser.path.regs.2, entry.guard,
      entry.fields.argument, ⟨ra, caller, k, n, c, x, y, z, vm, entry.saved⟩,
      encodingKept entry.call⟩
  obtain ⟨v, path⟩ := EncodingEntry.parseKeyWith state entry.call parser.engine
    (entry.code 3 rfl) (parser.code 5 rfl) (parser.code 2 rfl)
    (btcdFlagArgument_skipSignature flags off).1 (btcdFlagArgument_skipKey flags).1
  have keyBytes := entry.keyBytes.afterPolicy path.frame
  refine ⟨v, path, ?_, entry.sigBytes.afterPolicy path.frame, ?_, parser.kept.trans path.held.kept⟩
  · refine ⟨path.pc, (parser.code 1 rfl).after path.held.kept, path.held.stack, path.link,
      ?_, writable (by decide) (by decide), path.args.2.1.trans keyBytes.1, ?_, ?_⟩
    · rw [path.held.stack]
      exact ⟨by decide, writable (by decide) (by decide)⟩
    · rw [path.args.1]
      exact keyBytes.2.1.access
    rw [path.args.1]
    exact keyBytes.2.2.1
  apply entry.fields.after
  intro addr width read
  exact path.frame.1 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
