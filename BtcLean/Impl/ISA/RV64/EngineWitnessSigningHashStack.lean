import BtcLean.Impl.ISA.RV64.ExecuteSigningHashAllocate
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashMethods

/-!
  # The double-hash driver stack

  Checked claims:
  * The signing link and saved closure straddle the driver result.
  * All three regions stay below the first signing header field.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

/-- The caller's link is 104 bytes above the driver's own link. -/
def driverSP : Word := signingSP - 104

/-- The driver stores the link and the closure address before clearing
the 32 bytes returned to the signing caller. -/
def driverStack (m : Memory) : Memory :=
  storeLE 32 (driverSaved m driverSP (btcdRV64CalcSignatureHashBase + 502)
    (signingSP + 208)) (driverSP + 112) 0

/-- Both initial saves fit in the 152-byte span. -/
theorem driverSaved_frame (m : Memory) :
    Framed m (driverSaved m driverSP (btcdRV64CalcSignatureHashBase + 502)
      (signingSP + 208)) driverSP 152 := by
  intro a n gap
  erw [driverSaved, (gap.storeField 144 8 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store]

/-- The subsequent clear fits between the outer link and the closure. -/
theorem driverStack_frame (m : Memory) :
    Framed m (driverStack m) driverSP 152 := by
  intro a n gap
  erw [driverStack, (gap.storeField 112 32 (by decide)).read_store]
  exact driverSaved_frame _ _ _ gap

/-- The two saved links and the closure are read at their real addresses. -/
theorem driverStack_words (m : Memory) :
    let out := driverStack m
    readLE out driverSP 8 = btcdRV64CalcSignatureHashBase + 502 ∧
    readLE out signingSP 8 = readLE m signingSP 8 ∧
    readLE out (driverSP + 144) 8 = signingSP + 208 := by
  dsimp only [driverStack, driverSaved]
  refine ⟨?_, ?_, ?_⟩
  · iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
