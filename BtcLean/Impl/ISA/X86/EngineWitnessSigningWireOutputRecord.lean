import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputPayload

/-!
  # Three x86-64 writes for one complete output

  Checked claims:
  * The active amount, length and payload share the same effective row.
  * The reached caller resumes at the next output cursor.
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

/-- A completed output follows three ordered SHA requests, each with
its own independent private stack and all prior bytes retained. -/
structure OutputWritten (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (privateStack : Fin 3 → Memory) (s z : State) : Prop where
  /-- The starting state is the live output writer. -/
  start : OutputInvocation tx i hash sig method ptr q n s
  /-- The amount, count and script are submitted in order. -/
  path : ∃ a b,
    AmountUpdate tx i hash sig method ptr q n (privateStack 0) s a ∧
    OutputLengthUpdate tx i hash sig method ptr q n (privateStack 1) a b ∧
    OutputScriptUpdate tx i hash sig method ptr q n (privateStack 2) b z
  /-- The final return leaves the receiver ready for the next output. -/
  returned : OutputReturned tx i hash sig method ptr q n z

/-- The original slice and header determine the complete output under
three independent private stack choices. -/
theorem OutputInvocation.write (inv : OutputInvocation tx i hash sig method ptr q n s)
    (privateStack : Fin 3 → Memory) :
    ∃ z, OutputWritten tx i hash sig method ptr q n privateStack s z := by
  obtain ⟨a, amount, sent⟩ := inv.transmitAmount (privateStack 0)
  obtain ⟨b, len, counted⟩ := sent.transmitLength (privateStack 1)
  obtain ⟨z, data, done⟩ := counted.transmit (privateStack 2)
  exact ⟨z, inv, ⟨a, b, amount, len, data⟩, done⟩

/-- The checked nil result enters the back edge using the restored
cursor, count and original effective output table. -/
theorem OutputWritten.resume {privateStack : Fin 3 → Memory}
    (done : OutputWritten tx i hash sig method ptr q n privateStack s z) :
    ∃ v, CheckedTrace (hashAccess done.returned.held.ctx.space.outputs.grant) z v ∧
      OutputCursor tx i hash sig method ptr q (n + 1) v :=
  done.returned.held.resume done.returned.ready done.returned.pc done.returned.result.1
    done.returned.caller

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
