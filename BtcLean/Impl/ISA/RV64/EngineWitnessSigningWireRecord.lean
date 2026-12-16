import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireEncoded

/-!
  # All five writes for an RV64 input

  Checked claims:
  * Every active input produces the next complete prefix.
  * Each of the five SHA calls has its own independent private stack.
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

/-- A completed input includes five linked field transmissions on
consecutive states and the checked nil return to the main encoder. -/
structure InputWritten (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (privateStack : Fin 5 → Memory) (s z : State) : Prop where
  /-- The input entry retains the effective record. -/
  start : InputInvocation baseMem tx i h sig method ptr n s
  /-- Each field starts in the state where the preceding one finished. -/
  path : ∃ a b c d,
    InputHashUpdate baseMem tx i h sig method ptr n (privateStack 0) s a ∧
    InputIndexUpdate baseMem tx i h sig method ptr n (privateStack 1) a b ∧
    InputLengthUpdate baseMem tx i h sig method ptr n start.held.outpoint (privateStack 2) b c ∧
    InputScriptUpdate baseMem tx i h sig method ptr n start.held.outpoint (privateStack 3) c d ∧
    InputSequenceUpdate baseMem tx i h sig method ptr n start.held.scriptBytes (privateStack 4) d z
  /-- The receiver contains all inputs through the current row in order. -/
  returned : InputReturned baseMem tx i h sig method ptr n
    (SerializerInputs.bytes start.held.ctx.effective (n + 1)) z

/-- Every called input helper reaches its measured return, advancing
the stream by the independently encoded effective input. -/
theorem InputInvocation.write (inv : InputInvocation baseMem tx i h sig method ptr n s)
    (privateStack : Fin 5 → Memory) :
    ∃ z, InputWritten baseMem tx i h sig method ptr n privateStack s z := by
  obtain ⟨a, hash, first⟩ := inv.transmitHash (privateStack 0)
  obtain ⟨b, index, port⟩ := first.transmitIndex (privateStack 1)
  obtain ⟨c, len, counted⟩ := port.transmitLength port.held.prefixRoom (privateStack 2)
  obtain ⟨d, z, data, seq, done⟩ :=
    counted.finish inv.held (privateStack 3) (privateStack 4)
  exact ⟨z, inv, ⟨a, b, c, d, hash, index, len, data, seq⟩, done⟩

/-- The actual nil return permits the checked back edge to the next cursor. -/
theorem InputWritten.resume {privateStack : Fin 5 → Memory}
    (done : InputWritten baseMem tx i h sig method ptr n privateStack s z) :
    ∃ v, CheckedTrace permissions z v ∧ InputCursor baseMem tx i h sig method ptr (n + 1) v :=
  done.returned.held.resume done.returned.ready done.returned.pc done.returned.caller
    done.returned.result.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
