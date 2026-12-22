import BtcLean.Impl.ISA.RV64.EngineWitnessSigStore

/-!
  # RV64 stack and caller reads after the Boolean push

  Checked claims:
  * The stack now contains exactly the empty slice.
  * The two stores to the engine and slot regions preserve the
    transaction, caller links and fixed engine fields.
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

variable {e f : State}

variable {addr width : Word}

/-- CHECKSIG leaves the selected slice in the allocated main stack. -/
theorem SigPlaced.fieldsWith {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) addr width width := by
  rw [stored.2.2.2.2.2.2]
  exact StackPush.fields (d := 0) (slots := 1003) orig.header
    (separate (by decide) (by decide) (by decide)) addr width width

/-- With clear flags the published slice occupies the first slot. -/
theorem SigPlaced.fields (stored : SigPlaced e f addr width) (orig : SigOrigin a e) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) addr width width :=
  stored.fieldsWith orig

/-- The only writes on the result push are the depth and first header. -/
theorem SigPlaced.read (stored : SigPlaced e f addr width) {x : Word} {n : Nat}
    (depth : DisjointRead (window 0 + 296) 8 x n)
    (slot : DisjointRead (window 2) 24 x n) :
    readLE f.mem x n = readLE e.mem x n := by
  rw [stored.2.2.2.2.2.2]
  exact StackPush.read (main := window 2) (d := 0) depth slot e.mem addr width width

/-- Publishing the result preserves all earlier caller reads above the scratch
space and outside the depth in the engine. -/
theorem SigPlaced.higherWith {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits) :
    HashKept a.mem f.mem := by
  have array : Allocated permissions (prior 2) old (window 2) 24 :=
    Before.allocate (fun _ h => h) (by decide) (by decide)
  exact orig.higher.trans (fun _ _ held _ depth => stored.read depth (array.apart held))

/-- With clear flags the original caller fields survive the write. -/
theorem SigPlaced.higher (stored : SigPlaced e f addr width) (orig : SigOrigin a e) :
    HashKept a.mem f.mem :=
  stored.higherWith orig

/-- The execution keeps every protected initial byte outside the caller frame. -/
theorem SigPlaced.keptWith {init : Nat → Word} {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits)
    (call : CheckSigCallFrom m init sig h signature key s a) :
    Core.Heap.Preserved live old 296 m f.mem := by
  apply (call.2.1.2.2.kept.trans orig.kept).trans
  intro x n held _
  exact stored.read
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))
    ((equalWindow 2 (by decide) 24 (by decide)).apart held)

/-- With clear flags the original image survives the write. -/
theorem SigPlaced.kept (stored : SigPlaced e f addr width) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) :
    Core.Heap.Preserved live old 296 m f.mem :=
  stored.keptWith orig call

/-- Both enclosing handlers can still reload their original return PCs. -/
theorem SigPlaced.linksWith {init : Nat → Word} {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits)
    (call : CheckSigCallFrom m init sig h signature key s a) :
    readLE f.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE f.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  refine ⟨(stored.read ?_ ?_).trans orig.dispatch, ?_⟩
  · apply separate <;> decide
  · apply separate <;> decide
  exact ((stored.higherWith orig).read _ _ (by decide) (by decide) (by decide)).trans
    call.2.1.2.2.links.2

/-- With clear flags both enclosing return addresses survive the write. -/
theorem SigPlaced.links (stored : SigPlaced e f addr width) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) :
    readLE f.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE f.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 :=
  stored.linksWith orig call

/-- CHECKSIG leaves a single nil slice in the allocated main stack. -/
theorem SigStored.fields (stored : SigStored e f) (orig : SigOrigin a e) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) 0 0 0 := by
  exact SigPlaced.fields (addr := 0) (width := 0) stored orig

/-- The only writes on the false push are the depth and first header. -/
theorem SigStored.read (stored : SigStored e f) {x : Word} {n : Nat}
    (depth : DisjointRead (window 0 + 296) 8 x n)
    (slot : DisjointRead (window 2) 24 x n) :
    readLE f.mem x n = readLE e.mem x n := by
  exact SigPlaced.read (addr := 0) (width := 0) stored depth slot

/-- Pushing false preserves all earlier caller reads above the scratch
space and outside the depth in the engine. -/
theorem SigStored.higher (stored : SigStored e f) (orig : SigOrigin a e) :
    HashKept a.mem f.mem := by
  exact SigPlaced.higher (addr := 0) (width := 0) stored orig

/-- The execution keeps every protected initial byte outside the caller frame. -/
theorem SigStored.kept (stored : SigStored e f) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) :
    Core.Heap.Preserved live old 296 m f.mem := by
  exact SigPlaced.kept (addr := 0) (width := 0) stored orig call

/-- Both enclosing handlers can still reload their original return PCs. -/
theorem SigStored.links (stored : SigStored e f) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) :
    readLE f.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE f.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  exact SigPlaced.links (addr := 0) (width := 0) stored orig call

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
