import BtcLean.Impl.ISA.X86.EngineWitnessCloneGrant

/-!
  # The x86-64 copy helper’s typed allocation requests

  Checked claims:
  * The four type strides and pointer prefixes survive disjoint work.
  * The first request is the actual call with the measured link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The collector scans each record up to its final pointer word. -/
def CloneArray.ptrs : CloneArray → Word
  | .inPtrs | .outPtrs => 8
  | .inputs => 72
  | .outputs => 16

/-- Each descriptor supplies both element width and pointer prefix. -/
def CloneTypes (m : Memory) : Prop :=
  ∀ site : CloneArray, readLE m site.kind 8 = word site.width ∧
    readLE m (site.kind + 8) 8 = site.ptrs

/-- Earlier caller work outside the type data retains the four layouts. -/
theorem CloneTypes.after (sizes : CloneTypes m) (keep : Core.Heap.Preserved live old 296 m heap) :
    CloneTypes heap := by
  intro site
  obtain ⟨width, ptrs⟩ := sizes site
  cases site <;> constructor <;>
    rw [keep _ _ (RV64.EngineWitness.high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))] <;> assumption

/-- Each allocation call reaches the same runtime entry with the
corresponding typed arguments and the caller's actual pushed link. -/
structure CloneAsk (site : CloneArray) (n : Nat) (a : State) : Prop where
  /-- The helper called the linked allocator. -/
  pc : a.pc = btcdAMD64MakeSliceBase
  /-- These are the ABI registers needed after the call. -/
  caller : a.regs 4 = cloneSP ∧ a.regs 5 = cloneSP + 232 ∧
    a.regs 14 = 0x6000 ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- Both bounds use the same measured count. -/
  args : a.regs 0 = site.kind ∧ a.regs 3 = word n ∧ a.regs 1 = word n
  /-- The saved return address selects the corresponding continuation. -/
  link : readLE a.mem cloneSP 8 = btcdAMD64ShallowCopyTxBase + site.link
  /-- The actual target image is executable and available in memory. -/
  alloc : Loaded live old a.mem btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)

/-- The first reached request asks for a pointer for each input. -/
theorem CloneRequest.ask (start : CloneRequest body a b) :
    CloneAsk .inPtrs body.inputs.val.length b := by
  obtain ⟨sp, bp, g, _, lo, hi⟩ := start.caller
  exact ⟨start.pc, ⟨sp, bp, g, lo, hi⟩, start.args, start.link, start.alloc⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
