import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireScript

/-!
  # The counted x86-64 input script

  Checked claims:
  * The complete outpoint leaves room for the actual script prefix.
  * The measured CompactSize writer returns to the script helper at +61.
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

/-- The effective script length follows the complete outpoint. -/
def InputHeld.counted (held : InputHeld tx i hash sig method ptr q n m) : List UInt8 :=
  held.outpoint ++ CompactSize.encode (UInt64.ofNat held.item.scriptSig.code.val.length)

/-- The 36-byte outpoint leaves room even for the longest CompactSize encoding. -/
theorem InputHeld.prefixRoom (held : InputHeld tx i hash sig method ptr q n m) :
    held.outpoint.length + 9 < 2 ^ 64 := by
  have width : (Codec.encode held.item.prevout.vout).length = 4 := encodeBitVecLE_length _ _
  rw [InputHeld.outpoint, List.length_append, List.length_append, width,
    held.item.prevout.txid.property]
  have := held.room
  omega

/-- The active script is either empty or one of the two possible program encodings. -/
theorem InputHeld.scriptBound (held : InputHeld tx i hash sig method ptr q n m) :
    held.item.scriptSig.code.val.length ≤ 25 :=
  SerializerInputs.script (body := tx.body) (i := i) (method := method.toUInt32)
    (sig := sig) held.ctx.size held.active

/-- The writer after the active input's count, before sending any script bytes. -/
structure CountedScript (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (v : State) : Prop where
  /-- The same effective input is live. -/
  held : InputHeld tx i hash sig method ptr q n v.mem
  /-- The outer writer can resume from the saved words. -/
  input : WireInputSlots v.mem (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The inner helper still has the measured script and correct receiver. -/
  state : VariableCounted (btcdAMD64WriteTxInBufBase + 135) (inputProgram i n method ptr)
    (inputCapacity i n method) held.item.scriptSig.code.val.length prior q.fsBase v

/-- The checked parent and both nested calls follow one reached execution. -/
def InputLengthUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (scratch : Memory) (s v : State) :
    Prop :=
  ∃ port : InputPort tx i hash sig method ptr q n prior 69 s, ∃ t,
    VariableCall port.held.ctx.space.outputs.grant (btcdAMD64WriteTxInBufBase + 135)
      (inputProgram i n method ptr) (inputCapacity i n method)
      port.held.item.scriptSig.code.val.length prior s t ∧
    VariablePrefix (btcdAMD64WriteTxInBufBase + 135) (inputProgram i n method ptr)
      (inputCapacity i n method) port.held.item.scriptSig.code.val.length prior scratch t v

/-- Every choice of the nested SHA stack appends the actual script
length and retains the same row and caller through the checked return. -/
theorem InputPort.transmitLength (port : InputPort tx i hash sig method ptr q n prior 69 s)
    (fits : prior.length + 9 < 2 ^ 64) (scratch : Memory) :
    ∃ v, InputLengthUpdate tx i hash sig method ptr q n prior scratch s v ∧
      CountedScript tx i hash sig method ptr q n prior v := by
  obtain ⟨t, call⟩ := port.scriptCall
  have small := lt_of_le_of_lt port.held.scriptBound (by decide : 25 < 2 ^ 32)
  obtain ⟨v, update, frame, counted⟩ := call.entry.prefix call.ready small fits scratch
  have kept := call.frame.trans frame
  rw [call.tls, port.caller.2.2.2.1] at counted
  exact ⟨v, ⟨port, t, call, update⟩, port.held.after kept (by decide),
    port.input.keep kept le_rfl, counted⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
