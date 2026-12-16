import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputUpdate

/-!
  # The RV64 serializer completes an effective output

  Checked claims:
  * Three actual transmissions supply the measured wire fields in order.
  * The checked back edge advances the same table and index.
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

/-- The three consecutive SHA updates belong to one checked call of
the output writer with independent private scratch at each write. -/
structure OutputWritten (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (privateStack : Fin 3 → Memory) (s z : State) : Prop where
  /-- The effective row is identified at the original output call. -/
  start : OutputInvocation baseMem tx i h sig method ptr n s
  /-- The amount, script length and payload use consecutive reached states. -/
  path : ∃ a b, AmountUpdate baseMem tx i h sig method ptr n (privateStack 0) s a ∧
    OutputLengthUpdate baseMem tx i h sig method ptr n (privateStack 1) a b ∧
    OutputScriptUpdate baseMem tx i h sig method ptr n (privateStack 2) b z
  /-- The receiver holds the entire prefix through the current output. -/
  returned : OutputReturned baseMem tx i h sig method ptr n
    (SerializerOutputs.bytes start.held.ctx.effective (n + 1)) z

/-- The real output call returns to the encoder with a nil pair
and the complete current output added to the stream. -/
theorem OutputInvocation.write (inv : OutputInvocation baseMem tx i h sig method ptr n s)
    (privateStack : Fin 3 → Memory) :
    ∃ z, OutputWritten baseMem tx i h sig method ptr n privateStack s z := by
  obtain ⟨a, amount, first⟩ := inv.transmitAmount (privateStack 0)
  obtain ⟨b, count, second⟩ := first.transmitLength (privateStack 1)
  obtain ⟨z, update, done⟩ := second.transmit (privateStack 2)
  exact ⟨z, inv, ⟨a, b, amount, count, update⟩, done⟩

/-- The successful output return establishes the next comparison
with the incremented index and the next measured slot. -/
theorem OutputWritten.resume {privateStack : Fin 3 → Memory}
    (done : OutputWritten baseMem tx i h sig method ptr n privateStack s z) :
    ∃ v, CheckedTrace permissions z v ∧ OutputCursor baseMem tx i h sig method ptr (n + 1) v :=
  done.returned.held.resume done.returned.ready done.returned.pc done.returned.caller
    done.returned.result.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
