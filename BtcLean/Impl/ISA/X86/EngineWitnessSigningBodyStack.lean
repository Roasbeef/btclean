import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveReady
import BtcLean.Impl.ISA.X86.ExecuteSerializerBody

/-!
  # The sender closure on the encoder stack

  Checked claims:
  * The checked header and deferred release both name the
    allocated buffer. All ten stores precede the saved BP.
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

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- BX's channel and the allocation are captured for the deferred call. -/
def serializerCapture (m : Memory) : Memory :=
  serializerDeferMem (serializerHeader m serializerSP buffer) serializerSP buffer channel

/-- The encoder records the closure pointer and arms its return. -/
def serializerActive (m : Memory) : Memory :=
  serializerArmMem (serializerCapture m) serializerSP

/-- The body call pushes its own return word under the encoder frame. -/
def serializerStack (m : Memory) : Memory :=
  storeLE 8 (serializerActive m) poolSP (btcdAMD64TxEncodeBase + 319)

/-- The three slice stores leave all other loaded bytes intact. -/
theorem serializerHeader_frame (m : Memory) :
    Framed m (serializerHeader m serializerSP buffer) serializerSP 152 := by
  intro a n gap
  erw [serializerHeader, (gap.storeField 136 8 (by decide)).read_store,
    (gap.storeField 128 8 (by decide)).read_store, (gap.storeField 120 8 (by decide)).read_store]

/-- Capturing the slice for later release affects only the local frame. -/
theorem serializerCapture_frame (m : Memory) :
    Framed m (serializerCapture m) serializerSP 152 := by
  intro a n gap
  dsimp only [serializerCapture, serializerDeferMem]
  erw [(gap.storeField 96 8 (by decide)).read_store, (gap.storeField 112 8 (by decide)).read_store,
    (gap.storeField 104 8 (by decide)).read_store, (gap.storeField 88 8 (by decide)).read_store,
    (gap.storeField 80 8 (by decide)).read_store]
  exact serializerHeader_frame _ _ _ gap

/-- The armed closure stays wholly below the saved BP. -/
theorem serializerActive_frame (m : Memory) :
    Framed m (serializerActive m) serializerSP 152 := by
  intro a n gap
  erw [serializerActive, serializerArmMem, (gap.storeField 63 1 (by decide)).read_store,
    (gap.storeField 144 8 (by decide)).read_store]
  exact serializerCapture_frame _ _ _ gap

/-- All eleven writes fit between the new link and the saved BP. -/
theorem serializerStack_frame (m : Memory) :
    Framed m (serializerStack m) poolSP 160 := by
  intro a n gap
  erw [serializerStack, (gap.storeField 0 8 (by decide)).read_store]
  exact serializerActive_frame _ _ _ (gap.storeField 8 152 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
