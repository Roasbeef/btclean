import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireScript

/-!
  # The RV64 counted-byte writer slots

  Checked claims:
  * The saved slice and the two return links occupy separate offsets.
  * The measured location of the payload method remains executable.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The counted-byte helper has a 64-byte frame. -/
def wireVariableSP := wireInputSP - 64

/-- The internal count writer uses another 40 bytes. -/
def wireLengthSP := wireVariableSP - 40

/-- The fourth serializer image is the counted-byte method. -/
theorem SigningSerial.variableMethod (images : SigningSerial m) :
    Loaded live old m btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf
      (TextAccess permissions btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf.size) :=
  images 3 rfl

/-- The common local link, table and measured script fields of WriteVarBytesBuf. -/
def VariableSlots (m : Memory) (src len cap : Word) : Prop :=
  readLE m (wireVariableSP + 0) 8 = btcdRV64WriteTxInBufBase + 116 ∧
  readLE m (wireVariableSP + 72) 8 = writerPtr ∧
  readLE m (wireVariableSP + 80) 8 = hashPtr ∧
  readLE m (wireVariableSP + 96) 8 = src ∧
  readLE m (wireVariableSP + 104) 8 = len ∧
  readLE m (wireVariableSP + 112) 8 = cap

/-- The reached writer saves the three exact script fields while leaving
the input link between its own 64-byte frame and its argument area. -/
theorem ScriptInvocation.saved (call : ScriptInvocation baseMem tx i h sig method ptr n prior s) :
    let out := variableSaved s.mem wireVariableSP s.regs
    VariableSlots out (wireScriptAddress i n method ptr)
      (word call.held.item.scriptSig.code.val.length) (wireScriptCapacity i n method) ∧
      readLE out wireInputSP 8 = readLE s.mem wireInputSP 8 := by
  have link : ∀ m : Memory, readLE m wireInputSP 8 = readLE m (wireVariableSP + 64) 8 :=
    fun _ => rfl
  dsimp only [VariableSlots, variableSaved]
  rw [link, link s.mem]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, call.ret, call.writer.1,
    call.writer.2.1, call.script.1, call.script.2.1, call.script.2.2, and_self]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
