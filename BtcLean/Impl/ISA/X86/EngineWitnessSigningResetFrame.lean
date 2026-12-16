import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashState
import BtcLean.Impl.ISA.X86.ExecuteSigningResetExit
import BtcLean.Impl.ISA.HashInitial

/-!
  # The SHA-256 Reset footprints

  Checked claims:
  * The saved pointer and link fit below the driver's saved BP.
  * All Reset writes fit in the 120-byte allocation.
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

/-- Only the stack through the saved digest pointer may change
on entry to Reset. -/
theorem resetStack_frame (m : Memory) :
    Framed m (resetStack m driverSP hashPtr) driverSP 104 := by
  intro a n gap
  erw [resetStack, (gap.storeField 0 8 (by decide)).read_store,
    (gap.storeField 96 8 (by decide)).read_store]

/-- The four packed stores occupy the first 32 bytes of the digest. -/
theorem resetWords_frame (m : Memory) :
    Framed m (resetWords m hashPtr) hashPtr 32 := by
  intro a n gap
  erw [resetWords, (gap.storeField 24 8 (by decide)).read_store,
    (gap.storeField 16 8 (by decide)).read_store, (gap.storeField 8 8 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store]

/-- The digest after all six stores of the Reset method. -/
def resetMemory (m : Memory) : Memory := clearPair (resetWords m hashPtr) hashPtr 96

/-- Neither the initial words nor the counter pair affects any
bytes outside the runtime allocation. -/
theorem resetMemory_frame (m : Memory) :
    Framed m (resetMemory m) hashPtr 120 := by
  intro a n gap
  erw [resetMemory, clearPair, (gap.storeField 104 8 (by decide)).read_store,
    (gap.storeField 96 8 (by decide)).read_store]
  exact resetWords_frame m a n (gap.storeField 0 32 (by decide))

/-- The active caller and the Reset stores preserve the bounds of
the existing stack and heap footprint. -/
theorem HashFrame.reset (frame : HashFrame m heap 120) :
    HashFrame m (resetMemory (resetStack heap driverSP hashPtr)) 120 := by
  intro a n stack gap
  rw [resetMemory_frame _ _ _ gap,
    resetStack_frame _ _ _ (stack.storeField (shaScratch driverSP) 104 (by decide))]
  exact frame a n stack gap

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
