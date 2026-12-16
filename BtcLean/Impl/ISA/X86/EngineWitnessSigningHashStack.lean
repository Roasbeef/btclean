import BtcLean.Impl.ISA.X86.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashMethods
import BtcLean.Impl.ISA.X86.ExecuteSigningStartBuffer

/-!
  # The hash driver's two saves and allocation link

  Checked claims:
  * The measured stores stay in 160 stack bytes.
  * The outer +668 link lies between the old BP and zeroed result.
  * The closure pointer, old BP and +54 link can all be read back.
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

/-- The hash driver's stack pointer at the nested allocator call. -/
def driverSP : Word := signingSP - 112

/-- The seven stack stores between entering the driver and
entering the allocator, including the actual CALL link. -/
def driverStack (m : Memory) : Memory :=
  hashResultMemory (startHashMemory m driverSP (signingSP + 240) (signingSP + 208)) driverSP

/-- The prologue touches only its own 160-byte stack region. -/
theorem driverStack_frame (m : Memory) :
    Framed m (driverStack m) driverSP 160 := by
  intro a n gap
  erw [driverStack, hashResultMemory, clearPair, clearPair, startHashMemory,
    (gap.storeField 0 8 (by decide)).read_store,
    (gap.storeField 144 8 (by decide)).read_store,
    (gap.storeField 136 8 (by decide)).read_store,
    (gap.storeField 128 8 (by decide)).read_store,
    (gap.storeField 120 8 (by decide)).read_store,
    (gap.storeField 152 8 (by decide)).read_store,
    (gap.storeField 104 8 (by decide)).read_store]

/-- The old BP, outer return and closure address survive the two
zero stores, and the nested link gives the measured continuation. -/
theorem driverStack_words (m : Memory) :
    let out := driverStack m
    readLE out driverSP 8 = btcdAMD64DoubleHashRawBase + 54 ∧
    readLE out (driverSP + 104) 8 = signingSP + 240 ∧
    readLE out signingSP 8 = readLE m signingSP 8 ∧
    readLE out (driverSP + 152) 8 = signingSP + 208 := by
  dsimp only [driverStack, hashResultMemory, clearPair, startHashMemory]
  refine ⟨readLE_store64 .., ?_, ?_, ?_⟩
  · iterate 6 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · iterate 7 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  iterate 5 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
