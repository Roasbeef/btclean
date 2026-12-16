import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSequenceUpdate

/-!
  # Recovering the effective input encoding

  Checked claims:
  * The five exact payloads equal the next independent serializer prefix.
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

/-- The version and count, earlier records, hash, index, script count,
script and sequence are exactly the prefix ending after this input. -/
theorem InputHeld.encoded (held : InputHeld baseMem tx i h sig method ptr n m) :
    held.scriptBytes ++ Codec.encode held.item.sequence =
      SerializerInputs.bytes held.ctx.effective (n + 1) := by
  rw [SerializerInputs.step held.active, SerializerInputs.fields]
  simp only [InputHeld.scriptBytes, InputHeld.counted, InputHeld.outpoint, InputHeld.item,
    List.append_assoc]

/-- The two remaining transmissions for an input use independent
private stacks and leave the caller with precisely one more record. -/
theorem CountedScript.finish (origin : InputHeld baseMem tx i h sig method ptr n m)
    (state : CountedScript baseMem tx i h sig method ptr n origin.outpoint v)
    (script sequence : Memory) :
    ∃ t z, InputScriptUpdate baseMem tx i h sig method ptr n origin.outpoint script v t ∧
      InputSequenceUpdate baseMem tx i h sig method ptr n origin.scriptBytes sequence t z ∧
      InputReturned baseMem tx i h sig method ptr n
        (SerializerInputs.bytes origin.ctx.effective (n + 1)) z := by
  have room := origin.scriptRoom
  obtain ⟨t, payload, port⟩ := state.transmit script
    (lt_of_le_of_lt (Nat.le_add_right _ 4) room)
  have fits : origin.scriptBytes.length + 4 < 2 ^ 64 := by
    rw [InputHeld.scriptBytes, List.length_append]
    exact room
  obtain ⟨z, final, done⟩ := port.transmitSequence fits sequence
  refine ⟨t, z, payload, final, ?_⟩
  rw [← origin.encoded]
  exact done

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
