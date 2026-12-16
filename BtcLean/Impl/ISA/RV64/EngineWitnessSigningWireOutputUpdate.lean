import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputExit

/-!
  # The RV64 wire encoding through the current output

  Checked claims:
  * The effective script bytes follow its own amount and length.
  * Both linked epilogues retain the entire next prefix.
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

/-- An output script transmission traverses the actual method call,
its guarded update, and both checked returns. -/
def OutputScriptUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (scratch : Memory) (v z : State) : Prop :=
  ∃ state : OutputCounted baseMem tx i h sig method ptr n v,
    let script := state.held.item.scriptPubKey.code.val
    let link := btcdRV64WriteVarBytesBufBase + 116
    ∃ u t w, CheckedTrace permissions v u ∧
      OutputPayloadCall baseMem tx i h sig method ptr n state.held.counted u ∧
      ShaWriteRequest link state.held.counted script u ∧
      ShaWriteGrant scratch link state.held.counted script u t ∧
      CheckedTrace permissions t w ∧
      OutputPort baseMem tx i h sig method ptr n (state.held.counted ++ script) w ∧
      CheckedTrace permissions w z

/-- The amount, CompactSize length and payload contribute precisely
one effective output in order. -/
theorem OutputHeld.encoded (held : OutputHeld baseMem tx i h sig method ptr n m) :
    held.counted ++ held.item.scriptPubKey.code.val =
      SerializerOutputs.bytes held.ctx.effective (n + 1) := by
  rw [SerializerOutputs.step held.active, SerializerOutputs.fields]
  simp only [OutputHeld.counted, OutputHeld.item, List.append_assoc]

/-- Even an empty script reaches the writer. The sender comes back to
the loop with the next complete independent output prefix. -/
theorem OutputCounted.transmit (state : OutputCounted baseMem tx i h sig method ptr n v)
    (scratch : Memory) :
    ∃ z, OutputScriptUpdate baseMem tx i h sig method ptr n scratch v z ∧
      OutputReturned baseMem tx i h sig method ptr n
        (SerializerOutputs.bytes state.held.ctx.effective (n + 1)) z := by
  obtain ⟨u, trace, call⟩ := state.send
  have req := call.request state.held.scriptRoom
  obtain ⟨t, reply⟩ := req.grant scratch
  obtain ⟨w, run, port⟩ := call.exit reply
  obtain ⟨z, back, done⟩ := port.finish
  refine ⟨z, ⟨state, u, t, w, trace, call, req, reply, run, port, back⟩, ?_⟩
  rw [← state.held.encoded]
  exact done

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
