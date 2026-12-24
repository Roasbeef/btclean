import BtcLean.Impl.ISA.RV64.ScriptHashAdvanced

/-!
  # A digest and a commitment on the stack on RV64

  Two scripts of a P2SH spend run OP_HASH160 and push a commitment of 20 bytes.
  This record describes the state at the next opcode. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (ParseInput SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state `t` at the opcode after the push. OP_HASH160 started at the memory
`before` with the premises for `m`, and `d + 1` items were on the stack. The
premises of the loop now refer to `heap`. The digest at `left` is one of the
inputs. -/
structure Committed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m before heap : Memory)
    (old g vm pair main ra data cap index left right rcap : Word) (bytes : List UInt8)
    (depth pos d ordinal count cost : Nat) (same : Prop) (t : State) : Prop where
  /-- The premises of the loop. -/
  world : World p H (fun x => I x ∨ Inner left 20 x) heap old g vm pair main depth
  /-- The script. -/
  script : ParseInput p (fun x => I x ∨ Inner left 20 x) heap old g data cap bytes
  /-- The loop has called Step. -/
  ready : PushReady (fun x => (I x ∨ Inner left 20 x) ∨ H.records x) heap old vm main ra g data
    index bytes pos cap.toNat (d + 2) ordinal count t
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- What both opcodes took from the heap at most. -/
  grown : H.Grown cost m heap
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept vm before t.mem
  /-- The lower slots are unchanged. -/
  slots : PriorSlots main d before t.mem
  /-- The digest. -/
  first : SliceAt t.mem (StackPush.slot main d) left 20 20
  /-- The commitment. -/
  second : SliceAt t.mem (StackPush.slot main (d + 1)) right 20 rcap
  /-- The digest can be read. -/
  lefts : Span (fun x => I x ∨ Inner left 20 x) left 20 ∧ Span p.readable left 20
  /-- The commitment can be read. -/
  rights : Span (fun x => I x ∨ Inner left 20 x) right 20 ∧ Span p.readable right 20
  /-- They are different objects. -/
  distinct : right ≠ left
  /-- The comparison of the bytes. -/
  answer : (∀ j : Nat, j < 20 → heap (right + word j) = heap (left + word j)) ↔ same

end BtcLean.Impl.ISA.RV64.ScriptHash
