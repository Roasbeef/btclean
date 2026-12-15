import BtcLean.Impl.ISA.X86.EngineWitnessStripNext

/-!
  # The x86-64 separator filter and tokenizer frame

  Checked claims:
  * The two linked methods, original script bytes, tables and guard
    remain readable after writes to the nested tokenizer and filter frames.
  * These writes also preserve every earlier protected caller read.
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

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8} {pos : Nat}

/-- The complete tokenizer occupies the aligned 88-byte local. -/
def stripTok : Word := stripSP + 88

/-- The allowed writes run from the nested frame up through the
word containing the separator byte. -/
def StripFrame (m heap : Memory) : Prop :=
  Framed m heap (Next.frame stripSP) 352

/-- A write confined to the filter frame lies inside the combined range. -/
theorem StripFrame.localFrame (frame : Framed m heap stripSP 240) : StripFrame m heap :=
  fun _ _ gap => frame _ _ (gap.storeField 112 240 (by decide))

/-- Consecutive writes within the two frames have the same footprint. -/
theorem StripFrame.trans {out : Memory} (first : StripFrame m heap) (last : StripFrame heap out) :
    StripFrame m out := fun _ _ gap => (last _ _ gap).trans (first _ _ gap)

/-- The two frames preserve external reads from the selected caller. -/
theorem StripFrame.kept (frame : StripFrame m heap) :
    Core.Heap.Preserved live old 296 m heap :=
  fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)

/-- Live code, table data, ordered script bytes and guard for all
iterations of the filter on this script argument. -/
structure StripView (ptr : Word) (code : List UInt8) (m : Memory) : Prop where
  /-- The caller method is loaded and executable. -/
  strip : Loaded live old m btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw
    (UserSpan permissions.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
  /-- The same checked tokenizer used at construction remains executable. -/
  tokenizer : Loaded live old m btcdAMD64NextBase btcdAMD64Next
    (UserSpan permissions.executable btcdAMD64NextBase btcdAMD64Next.size)
  /-- The actual script is nonempty and fits in its original capacity. -/
  size : 0 < code.length ∧ code.length ≤ 25
  /-- All script bytes are readable. -/
  read : UserSpan permissions.readable ptr code.length
  /-- The script and lookup tables miss the whole combined frame. -/
  apart : OutsideTables (Next.frame stripSP) 352 ptr code.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The script came from the same selected removal result. -/
  contents : ∀ i (hi : i < code.length), m (ptr + word i) = code[i].toBitVec
  /-- The original live records determine each tokenizer lookup. -/
  tables : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The barrier stays disabled. -/
  disabled : readLE m btcdAMD64Barrier 4 = 0
  /-- The same guard admits the nested calls. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000

/-- No write in either frame changes any input to the next iteration. -/
theorem StripView.after (view : StripView ptr code m) (frame : StripFrame m heap) :
    StripView ptr code heap :=
  ⟨view.strip.after frame.kept, view.tokenizer.after frame.kept, view.size, view.read, view.apart,
    fun i hi => (Framed.byte frame view.apart.1 hi).trans (view.contents i hi),
    Framed.tables frame view.apart view.tables,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans view.disabled,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans view.guard⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
