import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputRecord

/-!
  # The finite x86-64 output loop

  Checked claims:
  * An active position contributes three measured SHA updates.
  * At exhaustion the receiver contains all effective output records.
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

/-- Every iteration shares its actual return state with the next test.
The private SHA stack may vary by index and by field. -/
inductive OutputTrace (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (choices : Nat → Fin 3 → Memory) : Nat → State → State → Type where
  /-- The final comparison reaches the witness test without reading another row. -/
  | stop {s u : State}
      (cur : OutputCursor tx i hash sig method ptr q
        (TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32) s)
      (exit : CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s u)
      (done : OutputsComplete tx i hash sig method ptr q u) :
      OutputTrace tx i hash sig method ptr q choices
        (TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32) s u
  /-- The same checked call and all three transmissions feed the next cursor. -/
  | more {n : Nat} {s t z v u : State} (cur : OutputCursor tx i hash sig method ptr q n s)
      (active : n < TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32)
      (step : CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t)
      (written : OutputWritten tx i hash sig method ptr q n (choices n) t z)
      (back : CheckedTrace (hashAccess written.returned.held.ctx.space.outputs.grant) z v)
      (rest : OutputTrace tx i hash sig method ptr q choices (n + 1) v u) :
      OutputTrace tx i hash sig method ptr q choices n s u

/-- A finite trace connects this cursor to the checked witness test. -/
def OutputWalk (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (choices : Nat → Fin 3 → Memory) (n : Nat) (s u : State) : Prop :=
  Nonempty (OutputTrace tx i hash sig method ptr q choices n s u)

/-- The number of outputs left to send decreases after each successful
call. At equality the stream contains the entire counted output vector. -/
theorem OutputCursor.walk {n : Nat} {s : State}
    (cur : OutputCursor tx i hash sig method ptr q n s)
    (choices : Nat → Fin 3 → Memory) :
    ∃ u, OutputWalk tx i hash sig method ptr q choices n s u ∧
      OutputsComplete tx i hash sig method ptr q u := by
  have length := (cur.ctx.outputLength cur.regular).1
  have bound := cur.bound.trans_eq length
  by_cases done : n = TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32
  · subst n
    obtain ⟨u, run, full⟩ := cur.exit length.symm
    exact ⟨u, ⟨.stop cur run full⟩, full⟩
  have active := lt_of_le_of_ne bound done
  obtain ⟨t, step, inv⟩ := cur.send (active.trans_eq length.symm)
  obtain ⟨z, written⟩ := inv.write (choices n)
  obtain ⟨v, back, next⟩ := written.resume
  obtain ⟨u, ⟨rest⟩, full⟩ := next.walk choices
  exact ⟨u, ⟨.more cur active step written back rest⟩, full⟩
termination_by TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32 - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
