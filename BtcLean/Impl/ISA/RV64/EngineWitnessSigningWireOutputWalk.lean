import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputRecord

/-!
  # The RV64 output serialization loop

  Checked claims:
  * Each active row executes three transmissions and the checked back edge.
  * At the exact effective count the loop enters the witness test.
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

variable {y z j s w x : State} {h sig : List UInt8} {output : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- Consecutive calls in the output loop share their actual states.
Each active row has its own three private SHA scratch choices. -/
inductive OutputTrace (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (choices : Nat → Fin 3 → Memory) : Nat → State → State → Type where
  /-- The last comparison exits at equality without a table dereference. -/
  | stop {t u : State}
      (cursor : OutputCursor baseMem tx i h sig method ptr (outputCount tx.body i method) t)
      (exit : CheckedTrace cursor.ctx.space.outputs.grant t u)
      (done : OutputsComplete baseMem tx i h sig method ptr u) :
      OutputTrace baseMem tx i h sig method ptr choices (outputCount tx.body i method) t u
  /-- The measured active slot reaches the output helper, completes all
  three fields and returns to the comparison before continuing. -/
  | more {n : Nat} {t s z v u : State} (cursor : OutputCursor baseMem tx i h sig method ptr n t)
      (active : n < outputCount tx.body i method)
      (call : CheckedTrace cursor.ctx.space.outputs.grant t s)
      (written : OutputWritten baseMem tx i h sig method ptr n (choices n) s z)
      (resume : CheckedTrace permissions z v)
      (rest : OutputTrace baseMem tx i h sig method ptr choices (n + 1) v u) :
      OutputTrace baseMem tx i h sig method ptr choices n t u

/-- A finite trace connects the current row to the loop exit
with the given private scratch choices for every row. -/
def OutputWalk (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (choices : Nat → Fin 3 → Memory) (n : Nat) (t u : State) : Prop :=
  Nonempty (OutputTrace baseMem tx i h sig method ptr choices n t u)

/-- For any earlier prefix, the number of remaining outputs decreases
on each back edge. At exhaustion the actual receiver holds the version,
all edited inputs and the counted vector of edited outputs in order. -/
theorem OutputCursor.walk {n : Nat} {t : State}
    (cursor : OutputCursor baseMem tx i h sig method ptr n t)
    (bound : n ≤ outputCount tx.body i method) (choices : Nat → Fin 3 → Memory) :
    ∃ u, OutputWalk baseMem tx i h sig method ptr choices n t u ∧
      OutputsComplete baseMem tx i h sig method ptr u := by
  by_cases done : n = outputCount tx.body i method
  · subst n
    obtain ⟨u, run, full⟩ := cursor.exit rfl
    exact ⟨u, ⟨.stop cursor run full⟩, full⟩
  have active := lt_of_le_of_ne bound done
  obtain ⟨s, start, inv⟩ := cursor.invoke active
  obtain ⟨z, written⟩ := inv.write (choices n)
  obtain ⟨v, back, next⟩ := written.resume
  obtain ⟨u, ⟨rest⟩, full⟩ := next.walk active choices
  exact ⟨u, ⟨.more cursor active start written back rest⟩, full⟩
termination_by outputCount tx.body i method - n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
