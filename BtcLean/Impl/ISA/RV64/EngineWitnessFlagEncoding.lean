import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParser
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEncoding
import BtcLean.Impl.ISA.Spend.EncodingFlags

/-!
  # The flagged RV64 signature encoding call

  The parser loads the last byte, saves it and passes just the
  preceding bytes to checkSignatureEncoding. This call takes the
  same branch for every consensus flag word.

  Checked claims:
  * The linked checker receives the shortened slice and original engine.
  * The key, signature, flag word and selected fields survive the spills.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token}
  {m : Memory} {s t : State} {flags : Script.Flags}

/-- The signature encoding call retains the selected method byte,
the full signature and the exact prefix supplied to the actual checker. -/
structure EncodingRequest (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (t u : State) (method : UInt8) : Prop where
  /-- The separate method byte is the original signature's final byte. -/
  last : signature.data.getLast? = some method
  /-- The parser makes the linked encoding call with this byte saved. -/
  call : EncodingCall permissions encodingSP method t u
  /-- The method word is the zero extension of the selected byte. -/
  saved : (readLE u.mem (encodingSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The original key remains readable. -/
  keyBytes : ParserSlice m u.mem (t.regs 10) (t.regs 11) key.data
  /-- The complete original signature remains readable. -/
  sigBytes : ParserSlice m u.mem (t.regs 13) (t.regs 14) signature.data
  /-- The check sees every byte up to the final method byte. -/
  prefixBytes : u.regs 12 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      u.mem (u.regs 11 + word j) = signature.data.dropLast[j].toBitVec)
  /-- The receiver is still the selected engine. -/
  engine : u.regs 10 = window 0
  /-- The original thread guard remains available. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- The selected constructor fields retain their original values. -/
  fields : ConstructorView m u.mem flags i
  /-- All protected live caller regions remain unchanged. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- Every linked method remains available in executable memory. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old u.mem base bytes (TextAccess permissions base bytes.size)

/-- Every represented signature reaches the encoding check with the
original receiver, even when only a hash-type byte was present. -/
theorem ParserCall.encoding (entry : ParserCall m flags i signature key s t) :
    ∃ method u, EncodingRequest m flags i signature key t u method := by
  obtain ⟨method, last, access, data, gap⟩ := entry.sigBytes.method
  have code := entry.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl
  obtain ⟨top, thread⟩ := entry.path.regs
  obtain ⟨u, call⟩ :=
    callEncodingWith (sp := encodingSP) code.1 code.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, entry.guard]; decide)
      entry.path.pc entry.sigBytes.lastOffset.2 access data gap
      (by rw [entry.engine]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [entry.engine]; simpa using entry.fields.argument)
      (btcdFlagArgument_hashType flags).1
      (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
  have kept := encodingKept call
  have sb := entry.sigBytes.kept call
  refine ⟨method, u, last, call, call.methodWord, entry.keyBytes.kept call, sb,
    sb.checkedPrefix call, call.engine.trans entry.engine,
    (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.guard,
    ?_, entry.kept.trans kept, fun j idx => (entry.code j idx).after kept⟩
  apply entry.fields.after
  intro addr n read
  exact call.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
