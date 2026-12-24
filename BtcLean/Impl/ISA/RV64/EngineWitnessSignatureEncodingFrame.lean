import BtcLean.Impl.ISA.RV64.EngineWitnessSignatureParserFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEncoding

/-!
  # The RV64 signature encoding frame for both key lengths

  The checker reads the original signature up to the hash-type byte.
  No read of the public key is needed to enter this call.

  Checked claims:
  * The existing encoding request supplies the common frame.
  * The parser reaches that frame with the original signature prefix,
    saved method, live memory and engine.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- The signature encoding call retains the selected method byte,
the full signature and the exact prefix supplied to the actual checker. -/
structure SignatureEncodingFrame (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (t u : State) (method : UInt8) : Prop where
  /-- The separate method byte is the original signature's final byte. -/
  last : signature.data.getLast? = some method
  /-- The parser makes the linked encoding call with this byte saved. -/
  call : EncodingCall permissions encodingSP method t u
  /-- The method word is the zero extension of the selected byte. -/
  saved : (readLE u.mem (encodingSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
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

/-- A checked request with a nonempty key has the same signature frame. -/
theorem EncodingRequest.signatureFrame {method : UInt8}
    (entry : EncodingRequest m flags i signature key t u method) :
    SignatureEncodingFrame m flags i signature t u method :=
  ⟨entry.last, entry.call, entry.saved, entry.sigBytes, entry.prefixBytes,
    entry.engine, entry.guard, entry.fields, entry.kept, entry.code⟩

/-- Every represented signature reaches the encoding check with the
original receiver, even when only a hash-type byte was present. -/
theorem SignatureParserFrame.encoding
    (entry : SignatureParserFrame m flags i signature s t) :
    ∃ method u, SignatureEncodingFrame m flags i signature t u method := by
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
  refine ⟨method, u, last, call, call.methodWord, sb,
    sb.checkedPrefix call, call.engine.trans entry.engine,
    (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.guard,
    ?_, entry.kept.trans kept, fun j idx => (entry.code j idx).after kept⟩
  apply entry.fields.after
  intro addr n read
  exact call.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
