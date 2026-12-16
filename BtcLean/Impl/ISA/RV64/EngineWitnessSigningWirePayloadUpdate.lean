import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePayloadExit

/-!
  # An actual script in the RV64 SHA stream

  Checked claims:
  * The measured length selects precisely the transmitted script.
  * The same operation covers omitted, shortened and intact scripts.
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

/-- The complete payload step checks both instruction traces and the
actual writer response, even if the incoming script is empty. -/
def InputScriptUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (scratch : Memory) (v z : State) : Prop :=
  ∃ state : CountedScript baseMem tx i h sig method ptr n prior v,
    let script := state.held.item.scriptSig.code.val
    let counted := prior ++ CompactSize.encode (UInt64.ofNat script.length)
    let link := btcdRV64WriteVarBytesBufBase + 116
    ∃ u t, CheckedTrace permissions v u ∧ PayloadCall baseMem tx i h sig method ptr n counted u ∧
      ShaWriteRequest link counted script u ∧ ShaWriteGrant scratch link counted script u t ∧
      CheckedTrace permissions t z

/-- Sending the saved script after its count reaches the sequence check
with that exact payload in the SHA stream under every private stack. -/
theorem CountedScript.transmit (state : CountedScript baseMem tx i h sig method ptr n prior v)
    (scratch : Memory) (room : (prior ++ CompactSize.encode
      (UInt64.ofNat state.held.item.scriptSig.code.val.length)).length +
        state.held.item.scriptSig.code.val.length < 2 ^ 64) :
    ∃ z, InputScriptUpdate baseMem tx i h sig method ptr n prior scratch v z ∧
      InputPort baseMem tx i h sig method ptr n
        (prior ++ CompactSize.encode (UInt64.ofNat state.held.item.scriptSig.code.val.length) ++
          state.held.item.scriptSig.code.val) 116 z := by
  obtain ⟨u, trace, call⟩ := state.send
  have req := call.request room
  obtain ⟨t, reply⟩ := req.grant scratch
  obtain ⟨z, run, port⟩ := call.exit reply
  exact ⟨z, ⟨state, u, t, trace, call, req, reply, run⟩, port⟩

/-- The complete signing input prefix before the sequence word. -/
def InputHeld.scriptBytes (held : InputHeld baseMem tx i h sig method ptr n m) : List UInt8 :=
  held.counted ++ held.item.scriptSig.code.val

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
