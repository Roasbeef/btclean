import BtcLean.Impl.ISA.X86.EngineWitnessParseHeld

/-!
  # The selected x86-64 key and signature parser requests

  Checked claims:
  * The prefix readback depends on the actual slice and its separation from scratch.
  * The actual public-key call receives all key bytes.
  * The conditional signature call receives exactly the original
    signature without its final byte, even when that prefix is empty.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}


variable {method : UInt8}

/-- The linked key call has all permissions and bytes required by the model. -/
theorem KeyParserEntry.request
    (entry : KeyParserEntry m body i sig h signature key s v out t result method) :
    ParseRequest result btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
      (btcdAMD64ParseBaseSigAndPubkeyBase + 331) key.data := by
  obtain ⟨read, write, scratch⟩ := parseAccess entry.path.stack
  exact ⟨entry.path.pc, entry.loaded, entry.path.stack, by rw [entry.path.stack, entry.path.link],
    read, write, scratch, entry.keyBytes.1, entry.keyBytes.2.1, entry.keyBytes.2.2.1⟩

/-- The two original byte strings survive the primitive calls and all
their private scratch writes. -/
theorem ParseHeld.slices (held : ParseHeld out u method)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice u.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice u.mem (out.regs 7) (out.regs 6) signature.data := by
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := 0x7000) (count := parseExtent) unlock
    (separate (by decide) (by decide) (by decide))
  have pk := entry.keyBytes
  have sb := entry.sigBytes
  exact ⟨⟨pk.1, pk.2.1, fun j hj => (held.frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩,
    sb.1, sb.2.1, fun j hj => (held.frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩

/-- The second request uses the saved pointer and decremented length,
which identify exactly the prefix of the same selected signature. -/
theorem ParseHeld.requestWith
    (held : ParseHeld out w method)
    (sigBytes : ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data)
    (gap : DisjointRead 0x7000 parseExtent (out.regs 7) signature.data.length)
    (code : Loaded live old out.mem btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
      (UserSpan permissions.executable btcdAMD64ECDSASignatureParsesBase
        btcdAMD64ECDSASignatureParses.size))
    (pc : w.pc = btcdAMD64ECDSASignatureParsesBase) (top : w.regs 4 = valueFrame + 48)
    (link : readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 358)
    (ptr : w.regs 0 = out.regs 7) (len : w.regs 3 = out.regs 6 + (-1)) :
    ParseRequest w btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
      (btcdAMD64ParseBaseSigAndPubkeyBase + 358) signature.data.dropLast := by
  have sb : ParserSlice w.mem (out.regs 7) (out.regs 6) signature.data :=
    ⟨sigBytes.1, sigBytes.2.1, fun j hj =>
      (held.frame.byte gap hj).trans (sigBytes.2.2.1 j hj), sigBytes.2.2.2⟩
  obtain ⟨read, write, scratch⟩ := parseAccess top
  refine ⟨pc, code.after held.kept, top, by rw [top, link],
    read, write, scratch, len.trans sb.prefix, ?_, ?_⟩
  · rw [ptr, List.length_dropLast]
    simpa using sb.2.1.field 0 (signature.data.length - 1) (by omega)
  intro j hj
  rw [ptr, List.getElem_dropLast]
  exact sb.2.2.1 j _

/-- The zero-word parser entry also supplies the same shortened signature request. -/
theorem ParseHeld.request (held : ParseHeld out w method)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key])
    (pc : w.pc = btcdAMD64ECDSASignatureParsesBase) (top : w.regs 4 = valueFrame + 48)
    (link : readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 358)
    (ptr : w.regs 0 = out.regs 7) (len : w.regs 3 = out.regs 6 + (-1)) :
    ParseRequest w btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
      (btcdAMD64ParseBaseSigAndPubkeyBase + 358) signature.data.dropLast :=
  held.requestWith entry.sigBytes
    (entry.separatedAt unlock (separate (by decide) (by decide) (by decide))).2
    (entry.code 0 rfl) pc top link ptr len

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
