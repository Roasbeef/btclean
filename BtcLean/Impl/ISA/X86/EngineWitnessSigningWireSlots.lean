import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsResume
import BtcLean.Impl.ISA.X86.ExecuteWireHash

/-!
  # The two x86-64 input writer frames

  Checked claims:
  * Both frames use the exact saved argument offsets.
  * The input writer saves its arguments without disturbing the original link.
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
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The input body frame extends 80 bytes below its incoming link. -/
def wireInputSP : Word := versionSP - 80

/-- The outpoint helper uses a nested link followed by a 40-byte frame. -/
def wirePointSP : Word := wireInputSP - 8 - 40

/-- At the outpoint writer's SHA calls the new link sits below the frame. -/
def wireHashSP : Word := wirePointSP - 8

/-- The input writer saves the body BP, incoming link and live arguments. -/
def WireInputSlots (m : Memory) (row : Word) : Prop :=
  readLE m (wireInputSP + 72) 8 = bodySP + 112 ∧
  readLE m (wireInputSP + 80) 8 = btcdAMD64TxEncodeBodyBase + 472 ∧
  readLE m (wireInputSP + 88) 8 = writerPtr ∧ readLE m (wireInputSP + 96) 8 = hashPtr ∧
  (readLE m (wireInputSP + 104) 4).truncate 32 = 0 ∧
  readLE m (wireInputSP + 112) 8 = row ∧ readLE m (wireInputSP + 120) 8 = buffer ∧
  readLE m (wireInputSP + 128) 8 = 8 ∧ readLE m (wireInputSP + 136) 8 = 8

/-- The outpoint helper retains its caller's BP and link, the writer,
the row and the two scratch words it later uses. -/
def WirePointSlots (m : Memory) (row : Word) : Prop :=
  readLE m (wirePointSP + 32) 8 = wireInputSP + 72 ∧
  readLE m (wirePointSP + 40) 8 = btcdAMD64WriteTxInBufBase + 69 ∧
  readLE m (wirePointSP + 48) 8 = writerPtr ∧ readLE m (wirePointSP + 56) 8 = hashPtr ∧
  readLE m (wirePointSP + 72) 8 = row ∧ readLE m (wirePointSP + 80) 8 = buffer ∧
  readLE m (wirePointSP + 96) 8 = 8

/-- The actual saves preserve the incoming link and establish the
writer and scratch readbacks from the measured arguments. -/
theorem InputInvocation.saved (inv : InputInvocation tx i hash sig method ptr q n s) :
    WireInputSlots (inputSaved s.mem wireInputSP s.regs) (s.regs 6) := by
  have link : readLE s.mem (wireInputSP + 80) 8 = btcdAMD64TxEncodeBodyBase + 472 := by
    rw [← inv.link, inv.caller.1]; rfl
  unfold WireInputSlots inputSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, Btcd.RiscV.readLE_store32,
    inv.caller.2.1, inv.writer.1, inv.writer.2, inv.slice.1, inv.slice.2.1,
    inv.slice.2.2, inv.versions.1, link, and_self, and_true, true_and]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
