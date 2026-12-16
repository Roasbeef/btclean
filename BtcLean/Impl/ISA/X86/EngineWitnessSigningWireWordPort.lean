import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireUpdate
import BtcLean.Impl.ISA.X86.ExecuteWireWordReturn

/-!
  # A common x86-64 four-byte writer state

  Checked claims:
  * The linked image and frame are selected for either measured 32-bit field.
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

variable {seq : Bool} {field : UInt32}

/-- The outpoint or input body contributes its current caller stack. -/
def wireWordSP (seq : Bool) : Word := if seq then wireInputSP else wirePointSP

/-- The helper's saved BP starts the protected region for each field. -/
def wireLimit (seq : Bool) : Nat :=
  (wireWordSP seq + if seq then 72 else 32).toNat

/-- The correct loaded method is selected for either checked write. -/
theorem SigningSerial.wordMethod (linked : SigningSerial m) (seq : Bool) :
    Loaded live old m (wireWordBase seq) (wireWordImage seq)
      (UserSpan permissions.executable (wireWordBase seq) (wireWordImage seq).size) := by
  cases seq
  · exact linked.pointMethod
  exact linked.inputMethod

/-- A checked writer continuation about to send a 32-bit field.
The pointer and all three source words are measured in its own frame. -/
structure WireWordPort (body : TxBody) (seq : Bool) (field : UInt32)
    (prior : List UInt8) (row : Word) (s : State) : Prop where
  /-- Earlier allocations delimit the readable input. -/
  space : TxCopy.Buffers permissions body
  /-- The receiver contains the previous prefix. -/
  ready : WireWriter s.mem prior
  /-- The earlier reply returned to its corresponding error test. -/
  pc : s.pc = wireWordBase seq + (if seq then 135 else 66)
  /-- The stack, thread and zero words survived that reply. -/
  caller : s.regs 4 = wireWordSP seq ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The actual error word is nil. -/
  ok : s.regs (if seq then 0 else 3) = 0
  /-- The caller saved its writer, digest object, row and scratch words. -/
  saved : readLE s.mem (wireWordSP seq + if seq then 88 else 48) 8 = writerPtr ∧
    readLE s.mem (wireWordSP seq + if seq then 96 else 56) 8 = hashPtr ∧
    readLE s.mem (wireWordSP seq + if seq then 112 else 72) 8 = row ∧
    readLE s.mem (wireWordSP seq + if seq then 120 else 80) 8 = buffer ∧
    readLE s.mem (wireWordSP seq + if seq then 136 else 96) 8 = 8
  /-- The measured row is readable. -/
  access : UserSpan space.outputs.grant.readable row 96
  /-- The four bytes at the chosen offset encode this field. -/
  value : (readLE s.mem (row + if seq then 88 else 32) 4).truncate 32 = field.toBitVec

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
