import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePayloadExit

/-!
  # Appending the effective x86-64 input script

  Checked claims:
  * The stream accommodates the counted script and the final sequence.
  * The variable helper returns to the actual input link with the submitted payload.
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

/-- The script payload immediately follows its own encoded length. -/
def InputHeld.scriptBytes (held : InputHeld tx i hash sig method ptr q n m) : List UInt8 :=
  held.counted ++ held.item.scriptSig.code.val

/-- At the end of the record, the five fields are precisely the next
prefix of the independent transaction encoding. -/
theorem InputHeld.encoded (held : InputHeld tx i hash sig method ptr q n m) :
    held.scriptBytes ++ Codec.encode held.item.sequence =
      SerializerInputs.bytes held.ctx.effective (n + 1) := by
  rw [SerializerInputs.step held.active, SerializerInputs.fields]
  simp only [InputHeld.scriptBytes, InputHeld.counted, InputHeld.outpoint, InputHeld.item,
    List.append_assoc]

/-- The script and its four-byte sequence fit in the SHA length counter. -/
theorem InputHeld.scriptRoom (held : InputHeld tx i hash sig method ptr q n m) :
    held.counted.length + held.item.scriptSig.code.val.length + 4 < 2 ^ 64 := by
  have bound := SerializerInputs.bound (i := i) (sig := sig) (method := method.toUInt32)
    held.ctx.space.bounds held.ctx.size (n + 1)
  change (SerializerInputs.bytes held.ctx.effective (n + 1)).length ≤ _ at bound
  have seq : (Codec.encode held.item.sequence).length = 4 := encodeBitVecLE_length _ _
  rw [← held.encoded, List.length_append, seq, InputHeld.scriptBytes, List.length_append] at bound
  exact lt_of_le_of_lt bound (by decide)

/-- The script transmission uses the slice saved on entering the
variable helper and returns through the input writer's link. -/
def InputScriptUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (scratch : Memory) (v t : State) :
    Prop :=
  ∃ counted : CountedScript tx i hash sig method ptr q n prior v,
    VariableUpdate counted.held.ctx.space.outputs.grant (btcdAMD64WriteTxInBufBase + 135)
      (inputProgram i n method ptr) (inputCapacity i n method) q.fsBase prior
      counted.held.item.scriptSig.code.val scratch v t

/-- The count and payload belong to the same effective script and the
readback gives the exact next prefix after the checked return to +135. -/
theorem CountedScript.transmit (origin : InputHeld tx i hash sig method ptr q n m)
    (counted : CountedScript tx i hash sig method ptr q n origin.outpoint v)
    (scratch : Memory) :
    ∃ t, InputScriptUpdate tx i hash sig method ptr q n origin.outpoint scratch v t ∧
      InputPort tx i hash sig method ptr q n origin.scriptBytes 135 t := by
  have fits := lt_of_le_of_lt (Nat.le_add_right _ 4) origin.scriptRoom
  obtain ⟨t, update⟩ := counted.state.transmit counted.held.ctx.space
    counted.held.sourceSlice (by decide) fits scratch
  exact ⟨t, ⟨counted, update⟩, counted.held.after update.frame (by decide),
    update.ready, counted.input.keep update.frame (by decide),
    update.pc, update.caller, update.result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
