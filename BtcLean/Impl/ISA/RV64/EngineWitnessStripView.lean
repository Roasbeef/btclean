import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCut
import BtcLean.Impl.ISA.RV64.ExecuteStripInvoke
import BtcLean.Impl.ISA.Spend.KeyHashTokens

/-!
  # The RV64 separator filter's live input

  Checked claims:
  * The two linked methods, original script bytes, tables and guard
    remain readable after writes to the nested tokenizer and filter frames.
  * These writes preserve the signing link between the local frame
    and its argument slots, and every earlier protected caller read.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The filter reserves 192 bytes below the signing helper's frame. -/
def stripSP : Word := signingSP - 192

/-- The complete tokenizer occupies the aligned 88-byte local. -/
def stripTok : Word := stripSP + 88

/-- The allowed writes run from the nested link up through the
separator byte at the top of the filter's argument area. The
signing helper's link between frame and argument slots is retained. -/
def StripFrame (m heap : Memory) : Prop :=
  Framed m heap (Next.frame stripSP) 329 ∧ readLE heap signingSP 8 = readLE m signingSP 8

/-- Filter writes missing the signing link satisfy the combined frame. -/
theorem StripFrame.localFrame (frame : Framed m heap stripSP 225)
    (link : readLE heap signingSP 8 = readLE m signingSP 8) : StripFrame m heap :=
  ⟨fun _ _ gap => frame _ _ (gap.storeField 104 225 (by decide)), link⟩

/-- Consecutive writes within the two frames have the same footprint. -/
theorem StripFrame.trans {out : Memory} (first : StripFrame m heap) (last : StripFrame heap out) :
    StripFrame m out :=
  ⟨fun _ _ gap => (last.1 _ _ gap).trans (first.1 _ _ gap), last.2.trans first.2⟩

/-- The two frames preserve external reads from the selected caller. -/
theorem StripFrame.kept (frame : StripFrame m heap) :
    Core.Heap.Preserved live old 296 m heap :=
  fun _ _ held gap => frame.1 _ _ (outside (by decide) (by decide) held gap)

/-- Live code, table data, ordered script bytes and guard for all
iterations of the filter on this script argument. -/
structure StripView (ptr : Word) (code : List UInt8) (m : Memory) : Prop where
  /-- The caller method is loaded and executable. -/
  strip : Loaded live old m btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw
    (TextAccess permissions btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
  /-- The same checked tokenizer used at construction remains executable. -/
  tokenizer : Loaded live old m btcdRV64NextBase btcdRV64Next
    (TextAccess permissions btcdRV64NextBase btcdRV64Next.size)
  /-- The actual script is nonempty and fits in its original capacity. -/
  size : 0 < code.length ∧ code.length ≤ 25
  /-- All script bytes are readable. -/
  read : Span permissions.readable ptr code.length
  /-- The script and lookup tables miss the whole combined frame. -/
  apart : OutsideTables (Next.frame stripSP) 329 ptr code.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The script came from the same selected removal result. -/
  contents : ∀ i (hi : i < code.length), m (ptr + word i) = code[i].toBitVec
  /-- The original live records determine each tokenizer lookup. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The barrier stays disabled. -/
  disabled : readLE m btcdRV64Barrier 4 = 0
  /-- The same guard admits the nested calls. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000

/-- No write in either frame changes any input to the next iteration. -/
theorem StripView.after (view : StripView ptr code m) (frame : StripFrame m heap) :
    StripView ptr code heap :=
  ⟨view.strip.after frame.kept, view.tokenizer.after frame.kept, view.size, view.read, view.apart,
    fun i hi => (Framed.byte frame.1 view.apart.1 hi).trans (view.contents i hi),
    Framed.tables frame.1 view.apart view.tables,
    (frame.1 _ _ (separate (by decide) (by decide) (by decide))).trans view.disabled,
    (frame.1 _ _ (separate (by decide) (by decide) (by decide))).trans view.guard⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
