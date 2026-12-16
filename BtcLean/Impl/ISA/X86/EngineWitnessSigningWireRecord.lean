import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSequence

/-!
  # A full x86-64 signing input at the SHA receiver

  Checked claims:
  * The measured input invokes all five transmissions in order.
  * The reached helper returns to the checked cursor increment with one more encoded row.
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

/-- A completed input follows five ordered SHA requests, each with
its own independent private stack and all prior bytes retained. -/
structure InputWritten (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (privateStack : Fin 5 → Memory) (s z : State) : Prop where
  /-- The starting state is the live input writer. -/
  start : InputInvocation tx i hash sig method ptr q n s
  /-- The actual transaction ID, index, length, payload and sequence
  requests occur in order on the same execution. -/
  path : ∃ a b c d,
    InputHashUpdate tx i hash sig method ptr q n (privateStack 0) s a ∧
    InputIndexUpdate tx i hash sig method ptr q n (privateStack 1) a b ∧
    InputLengthUpdate tx i hash sig method ptr q n start.held.outpoint (privateStack 2) b c ∧
    InputScriptUpdate tx i hash sig method ptr q n start.held.outpoint (privateStack 3) c d ∧
    InputSequenceUpdate tx i hash sig method ptr q n start.held.scriptBytes (privateStack 4) d z
  /-- The final return leaves the receiver ready for the next input. -/
  returned : InputReturned tx i hash sig method ptr q n z

/-- Each actual helper call sends the entire effective input and
returns with both error words nil, for every choice of private stacks. -/
theorem InputInvocation.write (inv : InputInvocation tx i hash sig method ptr q n s)
    (privateStack : Fin 5 → Memory) :
    ∃ z, InputWritten tx i hash sig method ptr q n privateStack s z := by
  obtain ⟨a, hashCall, first⟩ := inv.transmitHash (privateStack 0)
  obtain ⟨b, index, port⟩ := first.transmitIndex (privateStack 1)
  obtain ⟨c, len, counted⟩ := port.transmitLength port.held.prefixRoom (privateStack 2)
  obtain ⟨d, data, back⟩ := counted.transmit inv.held (privateStack 3)
  obtain ⟨z, seq, done⟩ := back.transmitSequence inv.held (privateStack 4)
  exact ⟨z, inv, ⟨a, b, c, d, hashCall, index, len, data, seq⟩, done⟩

/-- The checked nil result enters the back edge using the restored
cursor, count and original effective input table. -/
theorem InputWritten.resume {privateStack : Fin 5 → Memory}
    (done : InputWritten tx i hash sig method ptr q n privateStack s z) :
    ∃ v, CheckedTrace (hashAccess done.returned.held.ctx.space.outputs.grant) z v ∧
      InputCursor tx i hash sig method ptr q (n + 1) v :=
  done.returned.held.resume done.returned.ready done.returned.pc done.returned.result.1
    done.returned.caller

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
