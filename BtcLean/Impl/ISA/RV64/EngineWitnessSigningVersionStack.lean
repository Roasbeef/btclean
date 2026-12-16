import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyEntry
import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionCall

/-!
  # The local RV64 version writer stack

  Checked claims:
  * The two prologue blocks preserve all memory outside the argument frame.
  * The first return word and eight incoming arguments are readable at their linked slots.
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

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)

open BtcLean.Serialize

/-- The transaction body reserves 112 bytes below the serializer link. -/
def bodySP : Word := serializerSP - 112

/-- The body saves the actual caller and both interface words before testing capacity. -/
def versionStart (m : Memory) : Memory :=
  versionFrame m bodySP (btcdRV64TxEncodeBase + 202) writerPtr hashPtr buffer

/-- The caller's eight arguments are live before the first version load. -/
def versionLocals (m : Memory) : Memory :=
  versionArgs (versionStart m) bodySP (signingSP + 72) writerPtr hashPtr buffer

/-- The full prologue leaves disjoint reads unchanged. -/
theorem versionLocals_frame (m : Memory) : Framed m (versionLocals m) bodySP 176 := by
  intro a n gap
  rw [versionLocals, versionArgs_frame _ _ _ _ _ _ gap]
  exact versionFrame_frame _ _ _ _ _ _ gap

/-- The original link and eight argument words have the measured offsets. -/
def BodySlots (m : Memory) : Prop :=
  readLE m (bodySP + 0) 8 = btcdRV64TxEncodeBase + 202 ∧
  readLE m (bodySP + 120) 8 = signingSP + 72 ∧
  readLE m (bodySP + 128) 8 = writerPtr ∧ readLE m (bodySP + 136) 8 = hashPtr ∧
  (readLE m (bodySP + 144) 4).truncate 32 = 0 ∧
  (readLE m (bodySP + 148) 4).truncate 32 = 1 ∧
  readLE m (bodySP + 152) 8 = buffer ∧ readLE m (bodySP + 160) 8 = 8 ∧
  readLE m (bodySP + 168) 8 = 8

/-- Both spill groups leave the same arguments and caller in the reached frame. -/
theorem versionLocals_slots (m : Memory) : BodySlots (versionLocals m) := by
  dsimp only [BodySlots, versionLocals, versionArgs, versionStart, versionFrame]
  simp (disch := decide) only
    [DisjointRead.read_field, Scan.read_eight, readLE_store32]
  decide

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
