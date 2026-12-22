import BtcLean.Impl.ISA.RV64.EngineWitnessParseReply

/-!
  # RV64 parser service inputs

  Checked claims:
  * The prefix readback does not require the receiver flag word to be zero.
  * Both measured calls supply the mapped executable entry, the right
    link, a readable input, a writable spill and private stack.
  * The signature parser reads exactly the original push without its
    final hash type byte.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The linked target and caller, writable service memory and the
measured argument in the reached state. -/
structure ParseRequest (x : State) (base : Word) (image : Array (BitVec 8))
    (link : Word) (bytes : List UInt8) : Prop where
  /-- Execution reached the parser's first instruction. -/
  pc : x.pc = base
  /-- The linked parser code is installed at that address. -/
  loaded : Loaded live old x.mem base image (TextAccess permissions base image.size)
  /-- The stack points into the value parser's frame. -/
  stack : x.regs 2 = encodingSP
  /-- The service will resume the actual caller. -/
  ret : x.regs 1 = link
  /-- The pointer spill is permitted. -/
  spill : DataAccess permissions.writable (x.regs 2 + 8) 8
  /-- The service can write all bytes up to the caller's frame. -/
  scratch : Span permissions.writable 0x7000 parseScratch
  /-- The length argument counts the supplied bytes. -/
  length : x.regs 11 = word bytes.length
  /-- All bytes in the declared range are readable. -/
  access : Span permissions.readable (x.regs 10) bytes.length
  /-- The slice contents match the selected unlocking script. -/
  input : ∀ j (hj : j < bytes.length), x.mem (x.regs 10 + word j) = bytes[j].toBitVec

/-- The reached key call supplies the complete public key. -/
theorem KeyParserEntry.request
    (entry : KeyParserEntry m body i sig h signature key a s t u out method) :
    ParseRequest out btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data :=
  ⟨entry.path.pc, entry.loaded, entry.path.held.stack, entry.path.link,
    by rw [entry.path.held.stack]; exact ⟨by decide, writable (by decide) (by decide)⟩,
    writable (by decide) (by decide), entry.keyBytes.1, entry.keyBytes.2.1.access,
    entry.keyBytes.2.2.1⟩

/-- The original payload remains available wherever the preserved
live regions agree with the value parser's input memory. -/
theorem EncodingState.sliceWith {bits ptr len : Word} {bytes : List UInt8}
    (held : EncodingState t w method bits)
    (arg : ParserSlice m t.mem ptr len bytes) :
    ParserSlice m w.mem ptr len bytes :=
  ⟨arg.1, arg.2.1, fun _ hj => (held.kept.byte arg.2.1.backing arg.2.1.outside hj).trans
    (arg.2.2.1 _ hj), arg.2.2.2⟩

/-- The zero-word receiver preserves the same input bytes. -/
theorem EncodingState.slice {ptr len : Word} {bytes : List UInt8}
    (held : EncodingState t w method)
    (arg : ParserSlice m t.mem ptr len bytes) :
    ParserSlice m w.mem ptr len bytes :=
  held.sliceWith arg

/-- The reloaded signature pointer and shortened length name exactly
the original bytes before the hash method, even for an empty prefix. -/
theorem EncodingState.requestWith {bits : Word}
    (held : EncodingState t w method bits)
    (sigBytes : ParserSlice m t.mem (t.regs 13) (t.regs 14) signature.data)
    (code : Loaded live old t.mem btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (TextAccess permissions btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses.size))
    (pc : w.pc = btcdRV64ECDSASignatureParsesBase)
    (link : w.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270)
    (ptr : w.regs 10 = t.regs 13) (len : w.regs 11 = t.regs 14 + -1) :
    ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast := by
  have sb := held.sliceWith sigBytes
  refine ⟨pc, code.after held.kept, held.stack, link,
    by rw [held.stack]; exact ⟨by decide, writable (by decide) (by decide)⟩,
    writable (by decide) (by decide), len.trans sb.lastOffset.1, ?_, ?_⟩
  · rw [ptr, List.length_dropLast]
    simpa using sb.2.1.access.field 0 (signature.data.length - 1) (by omega)
  intro j hj
  rw [ptr, List.getElem_dropLast]
  exact sb.2.2.1 _ _

/-- The original zero-word parser makes the same checked signature request. -/
theorem EncodingState.request (held : EncodingState t w method)
    (entry : ParserEntry m body i sig h signature key a s t)
    (pc : w.pc = btcdRV64ECDSASignatureParsesBase)
    (link : w.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270)
    (ptr : w.regs 10 = t.regs 13) (len : w.regs 11 = t.regs 14 + -1) :
    ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast :=
  held.requestWith entry.sigBytes (entry.code 0 rfl) pc link ptr len

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
