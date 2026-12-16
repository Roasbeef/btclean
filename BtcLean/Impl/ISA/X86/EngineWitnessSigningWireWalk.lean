import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireComplete

/-!
  # The checked x86-64 signing input loop

  Checked claims:
  * An active row reaches five measured SHA transmissions and the real back edge.
  * Equal cursor and count reach the output path with the full input encoding.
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
inductive InputTrace (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (choices : Nat → Fin 5 → Memory) : Nat → State → State → Type where
  /-- The final comparison reaches the output path without reading another row. -/
  | stop {s u : State}
      (cur : InputCursor tx i hash sig method ptr q (inputCount tx.body method) s)
      (exit : CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s u)
      (done : InputsComplete tx i hash sig method ptr q u) :
      InputTrace tx i hash sig method ptr q choices (inputCount tx.body method) s u
  /-- The same checked call and all five transmissions feed the next cursor. -/
  | more {n : Nat} {s t z v u : State} (cur : InputCursor tx i hash sig method ptr q n s)
      (active : n < inputCount tx.body method)
      (step : CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t)
      (written : InputWritten tx i hash sig method ptr q n (choices n) t z)
      (back : CheckedTrace (hashAccess written.returned.held.ctx.space.outputs.grant) z v)
      (rest : InputTrace tx i hash sig method ptr q choices (n + 1) v u) :
      InputTrace tx i hash sig method ptr q choices n s u

/-- A finite trace connects this cursor to the checked output branch. -/
def InputWalk (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (choices : Nat → Fin 5 → Memory) (n : Nat) (s u : State) : Prop :=
  Nonempty (InputTrace tx i hash sig method ptr q choices n s u)

/-- The number of inputs left to send decreases after each successful
call. At equality the stream contains the entire counted input vector. -/
theorem InputCursor.walk {n : Nat} {s : State}
    (cur : InputCursor tx i hash sig method ptr q n s)
    (choices : Nat → Fin 5 → Memory) :
    ∃ u, InputWalk tx i hash sig method ptr q choices n s u ∧
      InputsComplete tx i hash sig method ptr q u := by
  have bound := cur.bound.trans_eq cur.ctx.length
  by_cases done : n = inputCount tx.body method
  · subst n
    obtain ⟨u, run, full⟩ := cur.exit
    exact ⟨u, ⟨.stop cur run full⟩, full⟩
  have active := lt_of_le_of_ne bound done
  obtain ⟨t, step, inv⟩ := cur.send (active.trans_eq cur.ctx.length.symm)
  obtain ⟨z, written⟩ := inv.write (choices n)
  obtain ⟨v, back, next⟩ := written.resume
  obtain ⟨u, ⟨rest⟩, full⟩ := next.walk choices
  exact ⟨u, ⟨.more cur active step written back rest⟩, full⟩
termination_by inputCount tx.body method - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
