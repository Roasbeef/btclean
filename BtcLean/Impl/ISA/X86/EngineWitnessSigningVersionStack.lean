import BtcLean.Impl.ISA.X86.ExecuteSerializerVersionCall
import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyMessage
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The first writer call stack

  Checked claims:
  * The measured stores stay between the writer local area
    and the end of the encoder argument slots.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


/-- The transaction writer reserves 112 bytes below the saved BP. -/
def bodySP : Word := poolSP - 120

/-- The SHA writer sees the return address below the local frame. -/
def versionSP : Word := bodySP - 8

/-- The first four stores preserve the caller BP, both writer
interface words and the allocated pointer. -/
def versionStart (m : Memory) : Memory :=
  versionFrame m bodySP (serializerSP + 152) writerPtr hashPtr buffer

/-- The three format and receiver fields use the measured values. -/
def versionSaved (m : Memory) : Memory :=
  versionArgs (versionStart m) bodySP (signingSP + 72)

/-- The last five spills save both writer words and the entire slice. -/
def versionLocals (m : Memory) : Memory :=
  versionSlice (versionSaved m) bodySP writerPtr hashPtr buffer

/-- No first spill affects memory outside the checked argument area. -/
theorem versionStart_frame (m : Memory) : Framed m (versionStart m) bodySP 184 := by
  intro a n gap
  erw [versionStart, versionFrame, (gap.storeField 160 8 (by decide)).read_store,
    (gap.storeField 144 8 (by decide)).read_store, (gap.storeField 136 8 (by decide)).read_store,
    (gap.storeField 112 8 (by decide)).read_store]

/-- Both format words and the transaction pointer are in the same frame. -/
theorem versionSaved_frame (m : Memory) : Framed m (versionSaved m) bodySP 184 := by
  intro a n gap
  erw [versionSaved, versionArgs, (gap.storeField 156 4 (by decide)).read_store,
    (gap.storeField 152 4 (by decide)).read_store, (gap.storeField 128 8 (by decide)).read_store]
  exact versionStart_frame _ _ _ gap

/-- The complete writer prologue leaves all other bytes alone. -/
theorem versionLocals_frame (m : Memory) : Framed m (versionLocals m) bodySP 184 := by
  intro a n gap
  erw [versionLocals, versionSlice, (gap.storeField 168 8 (by decide)).read_store,
    (gap.storeField 176 8 (by decide)).read_store, (gap.storeField 136 8 (by decide)).read_store,
    (gap.storeField 144 8 (by decide)).read_store, (gap.storeField 160 8 (by decide)).read_store]
  exact versionSaved_frame _ _ _ gap

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
