import BtcLean.Impl.ISA.X86.EngineWitnessEncodingSaved

/-!
  # The selected x86-64 signature without its hash type

  Checked claims:
  * The new call reaches checkSignatureEncoding after reading and
    saving the hash-type byte from the selected input.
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

/-- The checked call reads the selected hash type and links to the parser
while retaining the original argument words in their slots. -/
theorem ParserEntry.encoding
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ∃ t method, signature.data.getLast? = some method ∧
      EncodingCall permissions valueFrame out t ∧
      readLE t.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧
      EncodingSaved out t.mem method := by
  obtain ⟨positive, sig, free, method, last, byte⟩ :=
    entry.sigBytes.last (entry.separated unlock).2
  have code := entry.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl
  obtain ⟨t, call⟩ := callEncoding (sp := valueFrame) code.1 code.2.1
    (writable (by decide) (by decide))
    (by rw [entry.regs.2.2]; exact readable (by decide))
    (by rw [entry.regs.2.2, entry.guard]; decide)
    entry.pc entry.regs.1 (by rw [entry.engine]; exact readable (by decide))
    (by simpa using entry.flags)
    (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
    positive sig free
  refine ⟨t, method, last, call, encodingSaved call byte ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, mem⟩ := entry.path.1
  rw [mem]
  exact Scan.read_eight _ parserFrame _

/-- The byte parser's frame keeps each byte of either operand intact. -/
theorem ParserSlice.kept {a n : Word} {bytes : List UInt8}
    (slice : ParserSlice out.mem a n bytes)
    (gap : DisjointRead valueFrame 200 a bytes.length)
    (call : EncodingCall permissions valueFrame out t) : ParserSlice t.mem a n bytes :=
  ⟨slice.1, slice.2.1,
    fun j hj => (call.frame.byte gap hj).trans (slice.2.2.1 j hj), slice.2.2.2⟩

/-- The check's register arguments describe exactly the prefix, which
is empty when the signature contains only the hash-type byte. -/
theorem ParserSlice.checkedPrefix
    (slice : ParserSlice t.mem (out.regs 7) (out.regs 6) signature.data)
    (call : EncodingCall permissions valueFrame out t) :
    t.regs 1 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      t.mem (t.regs 3 + word j) = signature.data.dropLast[j].toBitVec) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ptr, count, _⟩ := call
  refine ⟨count.trans slice.prefix, ?_⟩
  intro j hj
  rw [ptr, List.getElem_dropLast]
  exact slice.2.2.1 _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
