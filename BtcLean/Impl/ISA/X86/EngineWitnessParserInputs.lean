import BtcLean.Impl.ISA.X86.EngineWitnessParserPath

/-!
  # The x86-64 signature parser's live arguments

  Checked claims:
  * The byte parser reads the original key and signature with their actual lengths.
  * The seven spilled words at its caller still encode the two slices and the VM.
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

variable {body : TxBody}

/-- The parser's spill area contains both slices and the engine in ABI order. -/
theorem ParserPath.saved (route : ParserPath v out) :
    readLE out.mem (parserFrame + 192) 8 = out.regs 0 ∧
    readLE out.mem (parserFrame + 200) 8 = out.regs 3 ∧
    readLE out.mem (parserFrame + 208) 8 = out.regs 1 ∧
    readLE out.mem (parserFrame + 216) 8 = out.regs 7 ∧
    readLE out.mem (parserFrame + 224) 8 = out.regs 6 ∧
    readLE out.mem (parserFrame + 232) 8 = out.regs 8 ∧
    readLE out.mem (parserFrame + 240) 8 = out.regs 9 := by
  obtain ⟨t, _, _, _, _, _, args, heap, area, mem⟩ := route.1
  obtain ⟨_, _, _, _, vm, a, b, c, x, y, z⟩ := args
  unfold Framed at area
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [mem, DisjointRead.read_store, Scan.read_eight, area, parserSaved, vm, a, b, c, x, y, z,
      and_self]

/-- The actual RAX and RDI parameters denote the bytes at these addresses
with their represented lengths. -/
def ParserSlice (m : Memory) (a n : Word) (bytes : List UInt8) : Prop :=
  n = word bytes.length ∧ UserSpan permissions.readable a bytes.length ∧
    (∀ j (hj : j < bytes.length), m (a + word j) = bytes[j].toBitVec) ∧
    0 < bytes.length ∧ bytes.length ≤ 520

/-- Both input pointers point inside the selected scriptSig and retain every
payload byte through the two calls and their checked prologues. -/
theorem ParserPath.inputsFrom (route : ParserPath v out)
    (popped : CheckSigPopped m sig signature key s t)
    (keyPtr : v.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode)
    (keyLen : v.regs 3 = word key.data.length)
    (sigPtr : v.regs 7 = sliceBase 0xc000 0 sig.length signature.opcode)
    (sigLen : v.regs 6 = word signature.data.length)
    (pk : ∀ j (hj : j < key.data.length), v.mem (v.regs 0 + word j) = key.data[j].toBitVec)
    (bytes : ∀ j (hj : j < signature.data.length),
      v.mem (v.regs 7 + word j) = signature.data[j].toBitVec)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice out.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data := by
  obtain ⟨_, _, _, _, _, a, b, _, x, y, _⟩ := route.2.1
  have keySize := unlock.bounds key (by simp)
  have sigSize := unlock.bounds signature (by simp)
  have frame : DisjointRead parserFrame 808 0xc000 sig.length := by
    have free : DisjointRead parserFrame 808 0xc000 1050 :=
      separate (by decide) (by decide) (by decide)
    simpa using free.field 0 sig.length (by simpa using unlock.pairLength)
  obtain ⟨ki, addr, fit⟩ := popped.second.source keySize.1
  obtain ⟨si, ptr, bound⟩ := popped.first.source sigSize.1
  rw [a, b, x, y]
  constructor
  · refine ⟨keyLen, keyPtr.symm ▸ popped.second.readable keySize.1, ?_, keySize⟩
    intro j hj
    have gap : DisjointRead parserFrame 808 (v.regs 0) key.data.length :=
      (keyPtr.trans addr).symm ▸ frame.field ki _ fit
    exact (route.2.2.byte gap hj).trans (pk j hj)
  refine ⟨sigLen, sigPtr.symm ▸ popped.first.readable sigSize.1, ?_, sigSize⟩
  intro j hj
  have gap : DisjointRead parserFrame 808 (v.regs 7) signature.data.length :=
    (sigPtr.trans ptr).symm ▸ frame.field si _ bound
  exact (route.2.2.byte gap hj).trans (bytes j hj)

/-- The original caller passes the same two nonempty slices to the parser. -/
theorem ParserPath.inputs (route : ParserPath v out)
    (ctx : VerifierContext m body i sig h signature key s v)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice out.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data := by
  obtain ⟨_, popped, _⟩ := ctx.call.path
  obtain ⟨keyPtr, keyLen, _, sigPtr, sigLen, _⟩ := ctx.call.words
  obtain ⟨pk, bytes⟩ := ctx.call.contents
  exact route.inputsFrom popped keyPtr keyLen sigPtr sigLen pk bytes unlock

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
